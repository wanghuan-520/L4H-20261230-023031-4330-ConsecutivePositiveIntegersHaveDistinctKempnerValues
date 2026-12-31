# Consecutive Kempner values at odd composite exponents

For a positive integer \(n\), write \(S(n)=\min\{m\ge1:n\mid m!\}\). Let \(r\) be odd and composite, and let \(D\) be its largest proper divisor. If \(p\) is any prime with \(p\ge D\), then

$$
S(p^r-1)\ne S(p^r)\quad\hbox{and}\quad S(p^r+1)\ne S(p^r).
$$

For example this covers both neighbors of \(p^{\ell^2}\) for every odd prime \(\ell\le p\), and both neighbors of \(p^r\) for every odd composite \(r\le p\). The issue opening treats prime exponents, and its follow-up treats upper neighbors for two even exponent families. The proof below uses the earlier critical-prime comparison. [Frozen statement](https://github.com/lean4human/L4H-20261230-023031-4330-ConsecutivePositiveIntegersHaveDistinctKempnerValues/blob/d4b8db295bf0b3992feb3412d040a39820937a7c/lean/targets/proposition/Target.lean) · [Earlier issue and follow-up](https://github.com/lean4human/L4H-20261230-023031-4330-ConsecutivePositiveIntegersHaveDistinctKempnerValues/issues/2)

## Necessary divisibility conditions

Suppose either coincidence occurs, and let \(m\) be the common value. The only prime dividing \(p^r\) is \(p\), so \(p\mid m\). Also \(m\le pr\), since the \(r\) multiples of \(p\) in \((pr)!\) give enough factors of \(p\).

Set \(A=p\) for the lower neighbor and \(A=-p\) for the upper neighbor. In either case the neighbor is \(|A^r-1|\), since \(r\) is odd. Its failing to divide \((m-1)!\) but dividing \(m!\) gives a prime \(q\mid m\), distinct from \(p\), with

$$
q^{v_q((m-1)!)+1}\mid A^r-1.
$$

In particular \(q\le m/p\le r\), and \(q^p\mid A^r-1\), because \(v_q((m-1)!)+1\ge m/q\ge p\). For \(q=2\), the quotient \((A^r-1)/(A-1)\) is odd. Consequently \(2^p\le |A-1|\le p+1\), which is impossible.

For odd \(q\), let \(d\) be the multiplicative order of \(A\) modulo \(q\). It divides both \(r\) and \(q-1\), so \(d<r\). Thus \(d\le D\), and if \(d>1\) then \(d\) is odd and \(q\ge2d+1\). The valuation identity

$$
v_q(A^r-1)=v_q(A^d-1)+v_q(r/d)
$$

follows by writing \(B=A^d\equiv1\pmod q\). Raising \(B\) to an exponent prime to \(q\) preserves \(v_q(B-1)\), by the finite geometric sum. Raising to \(q\) increases the valuation by exactly one. In the expansion of \((1+(B-1))^q-1\), the linear term has valuation \(v_q(B-1)+1\), the intermediate terms have larger valuation, and the final term has larger valuation as \(q\ge3\). Iteration proves the identity, also when \(A\) is negative.

If \(d=1\), the divisibility yields \(q^p\le (p+1)r\). If \(d>1\), then \(q\nmid A-1\), so the full \(q\)-part of \(A^d-1\) divides the geometric quotient. Its absolute value is at most \(\sum_{j=0}^{d-1}p^j\le(p+1)^{d-1}\) by the binomial theorem. Therefore

$$
(2d+1)^p\le q^p\le (r/d)(p+1)^{d-1}
$$

is necessary for each \(d>1\). The divisibility, order and valuation conditions remain necessary even when \(p<D\).

## Excluding both cases when \(p\ge D\)

Let \(s\) be the least prime divisor of \(r\). Then \(D=r/s\ge s\), so \(r\le D^2\le p^2\), and \(p\ge3\). For \(d=1\) and \(p\ge5\), the inequality \(3^p>(p+1)p^2\) contradicts \(q^p\le(p+1)r\). The exponential inequality holds at \(p=5\), and the right side increases by a factor less than three at each integer increment \(p\mapsto p+1\). If \(p=3\), the only odd composite \(r\le p^2\) is 9. Then distinctness \(q\ne p\) gives \(q\nmid r\), so the valuation identity forces \(q^p\le p+1\), again impossible.

For \(d>1\) it suffices to prove

$$
(2d+1)^p>p^2(p+1)^{d-1}\qquad(p\ge d\ge3).
$$

For fixed \(d\) the logarithmic derivative of the ratio at real \(x\ge d\) is \(\log(2d+1)-2/x-(d-1)/(x+1)\), which is strictly positive. Indeed, the subtracted terms sum to at most \(1+2/[x(x+1)]\le7/6\), whereas \(\log(2d+1)\ge\log7>\log4\ge4/3\). The last inequality follows from \(\log 2=2\operatorname{artanh}(1/3)>2/3\). At \(x=d\), the ratio exceeds \((2/d)(7/4)^{d-1}\), since \(2d+1>2d\) and \((2d+1)/(d+1)\ge7/4\). This expression exceeds one at \(d=3\), and increases thereafter at integer \(d\) by the factor \((7/4)d/(d+1)>1\). This proves the required inequality and contradicts the condition for \(d>1\).

The result leaves composite exponents for smaller prime bases and general consecutive inputs open. It is a written proof, with no Lean formalization in this note.
