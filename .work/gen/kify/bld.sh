#!/bin/bash
# usage: bld.sh MODULE [MODULE...]  -- builds each module (foreground, 560 s), logs to .work/gen/kify/<MODULE>.log
cd /home/user/scratch/lane-as1 || exit 1
source /home/user/QIprojects/.claude/skills/lean/scripts/lean_env.sh
for m in "$@"; do
  timeout 560 lake build "FormalResearch.SignUncertainty.$m" > ".work/gen/kify/$m.log" 2>&1
  rc=$?
  echo "== $m exit=$rc errors=$(grep -c 'error:' .work/gen/kify/$m.log) warnings=$(grep -c 'warning:' .work/gen/kify/$m.log)"
  grep -A6 'error:' ".work/gen/kify/$m.log" | head -${LINES_MAX:-40}
  [ $rc -ne 0 ] && [ $rc -ne 124 ] && tail -3 ".work/gen/kify/$m.log"
  [ $rc -eq 124 ] && echo "TIMEOUT: rerun to resume"
  [ $rc -ne 0 ] && break
done
