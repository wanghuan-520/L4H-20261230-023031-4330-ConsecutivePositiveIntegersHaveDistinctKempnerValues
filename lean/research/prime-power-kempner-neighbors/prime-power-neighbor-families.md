# Two prime-power subfamilies in the consecutive Kempner conjecture

Write $S(n)$ for the least positive $m$ such that $n\mid m!$. The exact Lean4Human target asks whether $S(n)\ne S(n+1)$ for every positive integer $n$. The following are partial results for that target. Let $p$ be prime.

1. If $s$ is an odd prime, then both neighbors of $p^{2s}$ have Kempner value different from $S(p^{2s})$.
2. The lower neighbor of $p^4$ has Kempner value different from $S(p^4)$ for every $p$.

## Common necessary condition

Suppose $S(p^r)=S(p^r+\delta)=m$, where $\delta\in\{-1,1\}$ and the neighbor is positive. Counting the $r$ multiples of $p$ up to $pr$ shows $m\le pr$. Minimality of $m$ gives $p\mid m$, since otherwise passing from $(m-1)!$ to $m!$ adds no $p$-valuation. Likewise there is a prime $q$ whose valuation on the neighboring input exceeds that in $(m-1)!$ and does not exceed that in $m!$. Thus $q\mid m$. It differs from $p$ because $q\mid p^r+\delta$. Hence $pq\mid m$, giving $q\le r$. There are $m/q-1$ multiples of $q$ below $m$, so the neighboring input is divisible by at least $q^{m/q}$, and in particular by $q^p$.

This specializes the published critical-prime argument of T. D. Noe. The exact necessary condition also appears in the team's local Lean theorem `critical_neighbor`. The arguments below are written proofs using this condition. [Noe's original discussion](https://www.primepuzzles.net/conjectures/conj_037.htm) · [Frozen Lean target](https://github.com/lean4human/L4H-20261230-023031-4330-ConsecutivePositiveIntegersHaveDistinctKempnerValues/blob/d4b8db295bf0b3992feb3412d040a39820937a7c/lean/targets/proposition/Target.lean)

## Exponent twice an odd prime, upper neighbor

Take $r=2s$ with $s$ an odd prime and $\delta=1$. The critical prime cannot be 2 since $p^{2s}+1$ is a square plus one, which is never divisible by four. For odd $q$ the order of $p$ modulo $q$ divides $4s$ and does not divide $2s$, since $p^{2s}$ is $-1$ modulo $q$. The only such orders are $4$ and $4s$. The bound $q\le2s$ forces order $4$, so $q\ge5$ and $q\mid p^2+1$. The odd-prime lifting-the-exponent identity gives
$$
v_q(p^{2s}+1)=v_q(p^2+1)+v_q(s).
$$
Consequently $q^p\le q^{v_q(s)}(p^2+1)\le q(p^2+1)$. If $p\ge3$, this contradicts $5^{p-1}>p^2+1$, which holds at $p=3$ and propagates because $5(p^2+1)>(p+1)^2+1$. If $p=2$, then the divisor of $p^2+1$ must be $q=5$. Having $q^2\mid p^{2s}+1$ forces $s=q=5$ by the valuation identity. Direct factorial divisibility gives $S(1024)=12$ and $S(1025)=41$.

## Exponent twice an odd prime, lower neighbor

Take $\delta=-1$. If $q$ is odd, the order of $p$ modulo $q$ divides $2s$ and $q-1$. The order cannot be $s$ or $2s$, since a positive even $q-1<2s$ cannot be a multiple of the odd prime $s$. The order is therefore 1 or 2, so $q$ divides exactly one of $p-1,p+1$. Lifting the exponent in $(p^2)^s-1$ gives
$$
v_q(p^{2s}-1)=v_q(p^2-1)+v_q(s).
$$
Thus $q^p\le q^{v_q(s)}(p+1)\le q(p+1)$. If $p\ge3$, this contradicts $3^{p-1}>p+1$, which holds at $p=3$ and persists as $p$ increases. If $p=2$, the odd prime $q$ must be 3, and having $q^2\mid p^{2s}-1$ forces $s=q=3$. Direct factorial divisibility gives $S(63)=7$ and $S(64)=8$.

For $q=2$, the prime $p$ is odd and $s$ is odd, so the quotient of $p^{2s}-1$ by $p^2-1$ is odd. The valuation of the latter is $v_2(p-1)+v_2(p+1)$. Exactly one of $p-1,p+1$ has valuation 1, giving $2^p\le 2(p+1)$. This is impossible for $p\ge5$, since the inequality is reversed at 5 and doubling the left side grows faster than adding 2 on the right. At $p=3$ the exact valuation is 3, so the stronger condition $2^{m/2}\mid 3^{2s}-1$ gives $m\le6$. But $v_3(6!)=2<2s$, so $S(3^{2s})>6$.

## Fourth power, lower neighbor

For $r=4$ and $\delta=-1$, $q\le4$ leaves $q=2$ or $q=3$. In the latter case $p\ne3$ and $p^2+1\equiv2\pmod3$. Since three divides only one of $p-1,p+1$, divisibility of $p^4-1=(p-1)(p+1)(p^2+1)$ by $3^p$ gives $3^p\le p+1$, impossible for $p\ge2$. If $q=2$ then $p$ is odd. The factor $p^2+1$ has two-adic valuation 1, and exactly one of $p-1,p+1$ also has valuation 1. Thus $2^p\le4(p+1)$, impossible for $p\ge5$ by checking 5 and doubling inductively. The case $p=3$ follows from $S(80)=6$ and $S(81)=9$. For $p=2$ direct calculation gives $S(15)=5$ and $S(16)=6$.

## Finite cross-check

The local command `python3 direct-factorial-check.py` updates $m!$ modulo each fixed input and returns at its first zero. It verifies the small exceptions above, as well as the triple $(1093,30,16493)$ at $n=3^{14}=4782969$. [Observed output](direct-factorial-check.log)
