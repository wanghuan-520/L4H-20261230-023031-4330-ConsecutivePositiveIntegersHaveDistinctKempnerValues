# 4330: eventual separation for fixed prime base and fixed odd part

The 1995 Prodanescu–Tutescu paper discusses the conjecture on printed pages 104–105. The authors give the shared-prime observation and explicitly leave the full conjecture unresolved. Their convention is \(S(1)=0\), whereas this task takes the least **positive** factorial index and \(S(1)=1\). The two conventions agree for arguments at least two. Issue 2 already covers prime exponents, several dyadic families, twice an odd prime, certain odd composite cases, and finite dyadic checks. Its third reply gives a one-sided inequality for an upper neighbor with fixed odd part. The separate argument below instead uses both sides of the exact factorial valuation threshold. [1995 paper](https://fs.unm.edu/SNJ/OnAConjectureConcerning-9.pdf#page=1) · [Issue 2 and replies](https://github.com/lean4human/L4H-20261230-023031-4330-ConsecutivePositiveIntegersHaveDistinctKempnerValues/issues/2) · [Earlier upper-neighbor inequality](https://github.com/lean4human/L4H-20261230-023031-4330-ConsecutivePositiveIntegersHaveDistinctKempnerValues/issues/2#issuecomment-8253071708)

## Fixed odd prime and odd part

For every fixed odd prime \(p\) and fixed positive odd integer \(u\), there are only finitely many \(s\ge1\) with
\[
S(p^{u2^s})=S(p^{u2^s}+1).
\]
When \(p\nmid u\), the following gives an explicit sufficient condition in elementary terms. Put \(D=2^s\) and let \(L\) be the number of base-\(p\) digits of \(uD\). Then equality is impossible whenever
\[
D>\max\{p+(p-1)L,\ p\lfloor u/2\rfloor\}.
\]

Let a common value be \(m=pt\). The minimality of \(S(p^{uD})\) implies \(p\mid m\), and the first \(uD\) multiples of \(p\) give \(1\le t\le uD\). A critical prime for the upper neighbor divides \(m\), differs from \(p\), and has exponent at least \(v_q((m-1)!)+1\). It cannot be 2 because \(uD\) is even, so the upper neighbor is congruent to 2 modulo 4, while \(S(p^{uD})\ge2p\ge6\). For odd \(q\), the order of \(p^u\) modulo \(q\) is exactly \(2D\). Thus \(q=2Da+1\) for a positive integer \(a\), and since \(q\mid t\) there is a positive integer \(b\) with
\[
t=(2Da+1)b=2Dc+b,\qquad c=ab,\qquad 1\le b\le c\le \lfloor u/2\rfloor.
\]
The last inequality follows from \(t\le uD\). If \(u=1\) this already excludes coincidence, as in Issue 2.

Let \(s_p(v)\) denote the base-\(p\) digit sum of \(v\), including \(s_p(0)=0\). Legendre's formula and minimality give
\[
pt-s_p(t)\ge(p-1)uD>p(t-1)-s_p(t-1).
\]
With \(\alpha=(p-1)u/p\), this gives
\[
0<t-\alpha D < 1+\frac{(p-1)L}{p},\qquad
2c-\alpha=\frac{t-\alpha D-b}{D}.
\]
When \(p\nmid u\), every integer lies at distance at least \(1/p\) from \(\alpha\). The sufficient inequality ensures both inputs of the difference in the last numerator lie between zero and \(D/p\). This gives \(|2c-\alpha|<1/p\), a contradiction. For each fixed \(p,u\), \(L\) grows only logarithmically in \(D\), proving eventual separation under \(p\nmid u\).

For \(p\mid u\), suppose a coincidence occurs for infinitely many \(s\). Pass to an infinite subsequence with fixed \(b,c\), possible because both are bounded in terms of \(u\). The last display then forces \(2c=\alpha\), and the first Legendre inequality gives \(s_p(t)\le pb\). In particular, for infinitely many \(s\), the number \(A2^s+b\), with fixed positive integer \(A=2c\), has digit sum bounded by the fixed number \(pb\). It has a representation as a sum of \(k\le pb\) powers of \(p\), with powers repeated according to digits. Choose a fixed \(k\) on an infinite subsequence, and consider
\[
A2^s+b-\sum_{j=1}^k p^{e_j}=0.
\]
Choose a minimally vanishing collection of terms that contains \(A2^s\). Such a collection is obtained by starting with all terms and discarding any proper vanishing collection avoiding that designated term, or retaining a smaller vanishing collection containing it, until none remains. The collection includes a negative term, since its positive terms cannot sum to zero. There are finitely many choices of the collection's index set. Divide by the selected negative term, moved to the right and made positive. The normalized variables are quotients of powers of 2 and \(p\), with the fixed constants in the coefficients. They lie in a fixed finite-rank subgroup of the coordinatewise rational multiplicative group. Minimality ensures no proper subsum of the left side is zero. The Evertse–Schlickewei–Schmidt theorem gives finitely many such normalized tuples for each choice. One coordinate is \(2^s/p^{e_j}\); its 2-adic valuation is \(s\), since \(p\) is odd. This contradicts infinitude. In the two-term case the normalized equation has one variable and finite solutions directly. This reasoning gives no explicit last exceptional exponent when \(p\mid u\). [Evertse–Schlickewei–Schmidt, Theorem 1.1, p. 807](https://arxiv.org/pdf/math/0409604v1#page=1)

## An all-exponent family using the refined threshold

For \(p=3,u=5\), the common-value candidate formula allows only \(t=2D+1,4D+1,4D+2\). At \(t=2D+1\), Legendre gives \(v_3((3t)!)\le(3t-1)/2=3D+1<5D\). At the same time \(v_3((12D)!)\ge4D+\lfloor4D/3\rfloor\ge5D\), so the exact threshold has \(t\le4D\). No candidate remains for any \(D=2^s,s\ge1\). The \(s=0\) case has prime exponent and is already covered by Issue 2. This all-\(s\) result for the upper neighbor of \(3^{5\cdot2^s}\) is outside the displayed \(u=5,p\ge7,s\ge3\) family in the earlier third reply. It uses the same critical-prime input and tightens the factorial-index step.

## A separate order argument for base three

Bang–Zsigmondy also gives families where the neighbor's value is strictly larger. For \(r\ge2\), a primitive prime \(q\) of \(3^{2r}-1\) has order \(2r\) and divides \(3^r+1\). If \(q\le3r\), the congruence \(q\equiv1\pmod{2r}\) leaves only \(q=2r+1\). For \(r\equiv1\pmod3\), this candidate is composite. For \(r\equiv0,5\pmod6\), the candidate is respectively \(1,11\pmod {12}\), so 3 is a square modulo \(q\). Its order would then divide \((q-1)/2=r\), a contradiction. Thus in all these classes \(S(3^r+1)\ge q>3r\ge S(3^r)\). At \(r=1\) direct values suffice.

For odd \(r>1\), a primitive divisor of \(3^r-1\) has order \(r\), so \(q\equiv1\pmod{2r}\) and 3 is necessarily a square modulo \(q\). If \(r\equiv1,3\pmod6\), the only candidate \(2r+1\le3r\) is respectively composite or \(7\pmod{12}\), in which latter case 3 is a nonsquare. Hence \(S(3^r-1)>S(3^r)\) in these classes. The primitive-divisor exceptions are irrelevant here. The lower-neighbor exponents are odd and at least three, and the upper-neighbor difference exponents \(2r\) are at least four with base 3 rather than 2. The quadratic-residue test is the elementary formula \((3/q)=1\) iff \(q\equiv\pm1\pmod{12}\), for odd \(q\ne3\). These families overlap some existing partial cases and reach additional composite exponents. For example, the lower-neighbor case \(r=21\) has largest proper divisor 7 and lies outside the earlier odd-composite condition for \(p=3\). The upper-neighbor case \(r=60\) lies outside the earlier displayed dyadic families and one-sided inequality. [Bang–Zsigmondy, Theorem 13](https://www.maths.ed.ac.uk/~chris/papers/n_squared6.pdf#page=6)

`check-thresholds.py` independently finds the exact prime-power factorial threshold by binary search and tests the critical-prime progression. It checked all \(1\le s\le12\) for \((p,u)=(3,5)\), and 2,212 small instances meeting the explicit sufficient inequality. The general fixed-parameter theorem and primitive-divisor cases are written proofs. The separately replayed Lean theorem `KempnerThreeFive.no_collision` proves the full base-three, odd-part-five family using the registered predicate. The unrestricted consecutive-integer conjecture remains open.

The admitted source cites T. D. Noe’s OEIS formulation. The 1995 paper records the earlier conjecture. The new arguments build on the critical-prime method used in Issue 2 and the earlier one-sided dyadic result. Codex (GPT-6) performed the written derivation, formalization and independent verification. Original contributions are licensed under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
