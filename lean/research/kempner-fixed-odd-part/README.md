# The upper neighbor of \(3^{5\cdot2^s}\)

The Lean theorem `KempnerThreeFive.no_collision` proves that
\(3^{5\cdot2^s}\) and \(3^{5\cdot2^s}+1\) have distinct positive
Kempner values for every natural \(s\). Its statement uses
`sameKempnerValue` from the exact frozen target. The auxiliary
module leaves the unrestricted consecutive-integer conjecture open.
[Frozen target](https://github.com/lean4human/L4H-20261230-023031-4330-ConsecutivePositiveIntegersHaveDistinctKempnerValues/blob/d4b8db295bf0b3992feb3412d040a39820937a7c/lean/targets/proposition/Target.lean) · [Earlier public partial results](https://github.com/lean4human/L4H-20261230-023031-4330-ConsecutivePositiveIntegersHaveDistinctKempnerValues/issues/2)

For \(s>0\), write \(D=2^s\). A hypothetical common index \(m\)
is of the form \(3t\): minimality forces the exponent of 3 to
increase at \(m\). The valuation bound \(v_3(m!)\le m/2\)
gives \(t>2D+1\), since \(D\ge2\). Counting only the multiples
of \(3\) and \(9\) in \((12D)!\) gives
\(v_3((12D)!)\ge 4D+\lfloor4D/3\rfloor\ge5D\), so \(t\le4D\).

A prime whose valuation is critical for the upper neighbor
divides that neighbor and \(m\). It differs from 3 and cannot
be 2, since the upper neighbor is 2 modulo 4 and \(m-1\ge2\).
For this odd prime \(q\), the residue \(3^5\) has order exactly
\(2D\), since its \(D\)-th power is \(-1\) and \(2D\) is a
power of two. Thus \(q=2Da+1\) with \(a\ge1\), and \(q\mid t\).
Writing \(t=qb=2D(ab)+b\), one has \(1\le b\le ab\). The case
\(ab=1\) gives \(t=2D+1\), and any \(ab\ge2\) gives \(t>4D\).
For \(s=0\), the upper neighbor has a factor 61 while \(3^5\)
already divides \(12!\).

With the topic’s pinned Mathlib dependencies built under `lean/environment`
and Lean 4.35.0 on PATH, run `sh replay.sh` from this directory. You can
pass the absolute path of an already prepared Lake environment with the
same manifest as the first argument. The script checks the frozen target’s
digest, builds both modules from source at trust level zero with warnings
as errors, and invokes `leanchecker`.

[General fixed-parameter theorem and references](EventualSeparation.md) ·
[Lean replay log](replay.log) · [Exact arithmetic check log](check-thresholds.log)
