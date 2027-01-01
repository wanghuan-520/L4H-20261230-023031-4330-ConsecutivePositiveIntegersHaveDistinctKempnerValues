from math import isqrt


def is_prime(n):
    return n >= 2 and all(n % q for q in range(2, isqrt(n)+1))


def valuation_factorial(n, p):
    total=0
    while n:
        n//=p
        total+=n
    return total


def thresholds(p,r):
    low=0
    high=r
    while high-low>1:
        k=(low+high)//2
        if valuation_factorial(p*k,p)>=r:
            high=k
        else:
            low=k
    return high


def critical_candidates(p,u,D):
    t=thresholds(p,u*D)
    return [q for q in range(2*D+1,t+1,2*D) if t%q==0 and is_prime(q)]


assert all(not critical_candidates(3,5,2**s) for s in range(1,13))
checks=0
for p in range(3,50,2):
    if not is_prime(p):
        continue
    for u in range(1,80,2):
        if not u%p:
            continue
        for s in range(1,13):
            D=2**s
            digits=0
            x=u*D
            while x:
                x//=p
                digits+=1
            if D>max(p+(p-1)*digits,p*(u//2)):
                assert not critical_candidates(p,u,D),(p,u,D)
                checks+=1
print('Critical-candidate exclusions checked through s=12 for p=3,u=5, and for',checks,'instances of the sufficient inequality.')
