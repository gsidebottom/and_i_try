    // ---- the reading (gen.py appends this to the start of `solve`)
    // Mode main: as `solve` chooses, as written or with the constants
    // substituted, and from the constants where both are over the input
    // limit and that reading fits it.  Mode third: from the constants with
    // the cap `third_cap`; where that fails, as mode main.
    let as_written_inputs = count_inputs(&plan);
    let as_written = (as_written_inputs, plan.checks_rel.len());
    let mut with_constants = as_written;
    let mut sub: Option<(Vec<Rel>, Vec<Vec<u32>>, Vec<u32>, Orientation)> = None;
    if !trail.is_empty() {
        let (sub_rels, sub_cls, sub_plain) = substitute(&rels, &rel_cls, &fixed);
        let sub_plan = orient(nvars, &sub_rels);
        with_constants = (count_inputs(&sub_plan), sub_plan.checks_rel.len() + sub_plain.len());
        sub = Some((sub_rels, sub_cls, sub_plain, sub_plan));
    }
    let over_limit = as_written.0.min(with_constants.0) > max_inputs;
    let mut third_failed: Option<String> = None;
    let third = match mode {
        Mode::Main if !trail.is_empty() && over_limit => {
            from_constants(nvars, &rels, &rel_cls, clauses, &fixed, &occurs, max_inputs)
        }
        Mode::Main => None,
        Mode::Third => {
            let t = from_constants(nvars, &rels, &rel_cls, clauses, &fixed, &occurs, third_cap);
            if t.is_none() {
                third_failed = Some(format!("the reading from the constants needs more than {} inputs", third_cap));
            }
            t
        }
    };
    let mut reading = "as_written";
    if let Some(p) = third {
        plan = p;
        reading = "from_constants";
    } else if let Some((sub_rels, sub_cls, sub_plain, sub_plan)) = sub {
        if with_constants <= as_written {
            rels = sub_rels;
            rel_cls = sub_cls;
            plan = sub_plan;
            plain_cls = sub_plain;
            reading = "with_constants";
        }
    }
    let Orientation { order, checks_rel, defined } = plan;
    Ok(ReadPlan { rels, rel_cls, plain_cls, used, fixed, occurs, order, checks_rel, defined, reading, as_written_inputs,
                  with_constants_inputs: with_constants.0, third_failed, n_xor: n_xor3 + n_xor2, n_and, n_table })
