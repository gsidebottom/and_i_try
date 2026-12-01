#!/bin/bash
# The loop forms of simbench at block sizes of 2 to 256 words on three ESIM certificates:
# 2^14 words a pass, 25 rounds that interleave the configurations, least thread CPU time of each.
#
#   cargo build --release && ./run_forms.sh > forms.log               performance cores
#   taskpolicy -b cargo build --release && taskpolicy -b ./run_forms.sh > forms.log
#                                                                     efficiency cores, background priority
#   FORMS="solver neon neon8" LWS="4 5 6 7 8 9" ./run_forms.sh        other forms and block sizes
#
# The default is the forms solver, kinds and neon at 2^1 to 2^8 words, 24 configurations.
# certs.txt names the certificates: "name path" a line.  At background priority the efficiency
# cores switch between two speeds about 2.5 times apart; the interleaved rounds and the least CPU
# time are what make the configurations comparable.
cd "$(dirname "$0")"
cfgs=""
for form in ${FORMS:-solver kinds neon}; do for lw in ${LWS:-1 2 3 4 5 6 7 8}; do cfgs="$cfgs $form:$lw"; done; done
for name in bwmdm_28_2.sanitized mdp-32-12-unsat sbdp4_136_2.sanitized; do
  cert=$(awk -v n="$name" '$1==n{print $2}' certs.txt)
  echo "== $name"
  ./target/release/simbench "$cert" 14 25 $cfgs
done
echo "== done"
