def kempner(n):
    remainder = 1 % n
    for m in range(1, n + 1):
        remainder = (remainder * m) % n
        if remainder == 0:
            return m
    raise AssertionError("n must divide n!")

for middle in (16, 64, 81, 1024, 3**14):
    triple = tuple(kempner(n) for n in range(middle - 1, middle + 2))
    print(f"n={middle} values (S(n-1), S(n), S(n+1))={triple}")
