"""冻结两个早期常数区间，验证后段分母排除与远段的替代输入。"""
from collections import deque
from math import isqrt
import gmpy2 as g

one = g.mpz(1)
first = 156250
last = 187500
far = 312500
precision = 1124096
error_bits = 1120000
height = one << 10000


def product_tree(factors):
    items = list(map(g.mpz, factors))
    while len(items) > 1:
        paired = [a*b for a, b in zip(items[::2], items[1::2])]
        if len(items) % 2:
            paired.append(items[-1])
        items = paired
    return items[0] if items else one


def primes_up_to(n):
    sieve = bytearray([1])*(n+1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(2, n+1) if sieve[p]]


def whole_lcm(primes, limit):
    powers = []
    for p in primes:
        if p > limit:
            break
        power = p
        while power*p <= limit:
            power *= p
        powers.append(power)
    return product_tree(powers)


def poly(n, coefficients):
    value = 0
    for c in coefficients:
        value = n * value + c
    return value


def recurrence(n):
    return (
        -1024*(2*n+5)*(2*n+3)*(2*n+1)*(n+2)*(n+1)*poly(n, [559455,5637736,21207869,35294652,21926016]),
        64*(2*n+5)*(2*n+3)*(n+2)*poly(n, [1208982255,14601112006,71554462078,181444545414,250049018747,176898555884,50159702880]),
        -6*(2*n+5)*poly(n, [440102548665,7075613606958,49182254436312,192978557313766,467319046780891,714892923466956,674376299494052,358497976451216,82191375084672]),
        3*(4*n+11)*(3*n+8)*(3*n+7)*(4*n+9)*(n+3)*poly(n, [559455,3399916,7651391,7554302,2760952])
    )


def e_bracket(index):
    old_p, p = g.mpz(1), g.mpz(3)
    old_q, q = g.mpz(1), g.mpz(1)
    for j in range(1, index+1):
        old_p, p = p, (4*j+2)*p+old_p
        old_q, q = q, (4*j+2)*q+old_q
    assert abs(old_p*q-p*old_q) == 2
    return sorted((g.mpq(old_p, old_q), g.mpq(p, q)))


def nearest(x):
    return (2*x.numerator + x.denominator) // (2*x.denominator)


def certified(bounds, B):
    a, b = (nearest(B*x) for x in bounds)
    assert a == b
    return a

def denominators(rows):
    top = max(rows)
    primes = primes_up_to(4*top)
    window = deque(map(g.mpz, (1, 4784, 74649344)), maxlen=3)
    result = {}
    for i in range(3, top+1):
        c = recurrence(i-3)
        value, rem = divmod(-sum(x*y for x,y in zip(c, window)), c[3])
        assert not rem
        window.append(value)
        if i in rows:
            L = whole_lcm(primes, 4*i)
            phi = product_tree(p for p in primes if p >= 7 and p*p > 3*i
                               and 2*(i % p) >= p and 3*(i % p) < 2*p)
            B, rem = divmod(L*value, phi << (5*i//2))
            assert rem == 0 and B > 0 and B % L == 0
            assert 8*L < (g.mpz(10)**i << (5*i//2))
            result[i] = B
    return result



def freeze_early():
    rows = (31250, 62500)
    Bs = denominators(set(rows))
    # 圆周率仅在此处用来恢复早期积分整数并复查旧误差。
    pi = []
    for rounding in (g.RoundDown, g.RoundUp):
        with g.context(precision=Bs[rows[-1]].bit_length()+81000, round=rounding):
            pi.append(g.mpq(g.const_pi()))
    e = e_bracket(39491)
    multiplier = whole_lcm(primes_up_to(30000), 30000)
    pi_residues = []
    for row, predicted in zip(rows, (12, 35)):
        B = Bs[row]
        A = certified(pi, B)
        assert max(abs(B*x-A) for x in pi) * (one << 80001) < 1
        N = certified(e, multiplier*B)
        beta, rem = divmod(B, 78125)
        assert rem == 0 and (N*pow(beta, -1, 125)) % 125 == predicted
        pi_residues.append(int(A*pow(beta, -1, 125) % 125))
    assert pi_residues[0] == pi_residues[1]
    print("早期两行的自然常数余数、归一化积分分子余数", (12, 35), pi_residues, flush=True)
    radius = g.mpq(1, one << 80001)
    low, high = e[0]+(A-radius)/B, e[1]+(A+radius)/B
    # 对和向外放宽到固定二进制位数，晚层只获这两个整数。
    scale = one << precision
    low_int, high_int = (low*scale)//1, -((-high*scale)//1)
    print("早期自然常数区间宽度倒数的整数部分位数、圆周率积分分母位数、向外放宽的和区间宽度倒数的整数部分位数",
          (1//(e[1]-e[0])).bit_length(), B.bit_length(),
          (scale//(high_int-low_int)).bit_length(), flush=True)
    return low_int, high_int, e[1]-e[0]


def sampled_groups():
    q0 = q = one
    j = 1
    start = end = None
    count = 0
    far_row = covered_until = None
    far_end = 6*far//5
    while True:
        m = (q.bit_length()-1)//10
        if first <= m <= last:
            if start is None:
                start = j, m
            end = j, m
            count += 1
        if m >= far and far_row is None:
            far_row = m
            print("区间内首末原组及其首行、组数、远处第一组及其首行",
                  start, end, count, (j, m), flush=True)
        if far_row is not None:
            assert covered_until is None or m <= covered_until+1
            covered_until = m+2
            if covered_until >= far_end:
                print("远段完整覆盖至行号、末组号及其首行", covered_until, j, m, flush=True)
                return far_row
        q0, q = q, (4*j+2)*q+q0
        j += 1


def certify_late_errors(primes, D, start, stop, bits):
    # 对整个区间有 4b_i >= 4784^i，B_i >= (4784/2^(5/2))^i。
    assert g.mpz(4784)**(2*start) > (one << (5*start+2*(bits+2)))
    assert 20*(start-2) > bits+3
    # 从每一小段末端的公倍数界住所有行。按素数幂更新公倍数。
    start_lcm = whole_lcm(primes, 4*start)
    jumps = []
    for p in primes:
        power = p
        while power <= 4*stop:
            if power > 4*start:
                jumps.append(((power+3)//4, p))
            power *= p
    jumps.sort()
    j = 0
    for left in range(start, stop+1, 128):
        right = min(left+127, stop)
        begin = j
        while j < len(jumps) and jumps[j][0] <= right:
            j += 1
        start_lcm *= product_tree(p for _, p in jumps[begin:j])
        assert 8*start_lcm < (g.mpz(10)**left << (5*left//2))
    assert start_lcm == D


def fraction_certificate(low, high, D, bits, cap):
    delta = one << max(precision-bits, 0)
    scale = one << precision
    left, right = (low-delta)*D, (high+delta)*D
    whole = left//scale
    left -= whole*scale
    right -= whole*scale
    assert 0 < left < right < scale
    # 在中点的小截断上寻找证书。验收回到原整数端点。
    search_bits = 2*cap.bit_length()+4000
    u, v = (left+right) >> (precision+1-search_bits), one << search_bits
    old_a, a, old_b, b = 0, 1, 1, 0
    while v:
        coeff, remainder = divmod(u, v)
        old_a, a = a, coeff*a+old_a
        old_b, b = b, coeff*b+old_b
        u, v = v, remainder
        if b > cap:
            break
    assert b > cap and g.gcd(a, b) == 1
    discrepancy = max(abs(b*left-a*scale), abs(b*right-a*scale))
    assert cap*discrepancy < scale
    print("晚段公倍数位数、放大后区间宽度倒数整数部分位数、证书分母位数、整数不等式剩余倍数的下整",
          D.bit_length(), (scale//(right-left)).bit_length(), b.bit_length(),
          scale//(cap*discrepancy), flush=True)
    return g.mpq(scale-cap*discrepancy, scale*b)


def block_gcd(primes, start, stop):
    """逐个素数直接求所有行约简除数的最小次数。"""
    factors = []
    for p in primes:
        if p > 4*start:
            break
        power = p
        while power*p <= 4*start:
            power *= p
        if p >= 7:
            end = min(stop, (p*p-1)//3, (power*p-1)//4)
            lo, hi = (p+1)//2, (2*p-1)//3
            pos = start % p
            hit = start+max(0, lo-pos) if pos <= hi else start+p-pos+lo
            if hit <= end:
                power //= p
        factors.append(power)
    return product_tree(factors)


def far_block_envelope(primes, low, high):
    limit = 10**10
    cutoff = 5*isqrt(limit)
    # 组号相邻时分母之比小于 4j+3，且 j <= 10(m+1)+1。
    assert 4*(10*(3*limit+1)+1)+3 < (one << 41)
    assert cutoff**2 > 12*limit
    assert 29*300 < 10000
    assert 33*300 < 10000
    for earliest in (limit+5, 101*limit//100+5):
        factors = []
        for p in primes:
            if p > cutoff:
                break
            power = p
            while power*p <= 4*earliest:
                power *= p
            factors.append(power)
        U = product_tree(factors)
        certificate = fraction_certificate(low, high, U, error_bits, height)
        print("所有三倍区段起点上限、统一分母中最大允许素数的上界、第一可用行上界、统一分母位数、证书给出的距离下界倒数整数部分位数",
              limit, cutoff, earliest, U.bit_length(), (1//certificate).bit_length(), flush=True)


def far_obstruction(primes, m, width):
    divisors = []
    for i in range(m, m+3):
        L = whole_lcm(primes, 4*i)
        phi = product_tree(p for p in primes if p >= 7 and p*p > 3*i
                           and 2*(i % p) >= p and 3*(i % p) < 2*p)
        G, rem = divmod(L, phi)
        assert rem == 0 and 8*G < (g.mpz(10)**i << (5*i//2))
        divisors.append(G)
    shared = g.gcd(*divisors)
    assert shared == block_gcd(primes, m, m+2)
    count = (shared*width)//1
    assert count >= 2
    print("远组三行共有除数位数、共有除数乘早期自然常数区间宽度的整数部分位数",
          shared.bit_length(), count.bit_length(), flush=True)


if __name__ == "__main__":
    low, high, width = freeze_early()
    far_row = sampled_groups()
    far_end = far_row*6//5
    primes = primes_up_to(4*far_end)
    D = whole_lcm(primes, 4*(last+2))
    certify_late_errors(primes, D, first, last+2, error_bits)
    gap = fraction_certificate(low, high, D, error_bits, height)
    # 整数余数的绝对值大于放大倍数乘二的四十万次方。
    assert g.mpz(4784)**(2*first)*gap.numerator**2 > (
        D**2*gap.denominator**2 << (5*first+800000))
    far_obstruction(primes, far_row, width)
    for end in (far_row*11//10, far_end):
        J = block_gcd(primes, far_row, end)
        volume = J*width
        exponent = (volume.numerator//volume.denominator).bit_length()-1 if volume >= 1 else -(
            ((volume.denominator-1)//volume.numerator).bit_length())
        print("远段末行、共同除数位数、相容网格数的长度（二进制数量级的下整）",
              end, J.bit_length(), exponent, flush=True)
        if end < far_end:
            assert volume > 2
        else:
            assert volume < 1
    large_D = whole_lcm(primes, 4*far_end)
    far_bits = 2500000
    far_cap = one << 5000
    certify_late_errors(primes, large_D, far_row, far_end, far_bits)
    assert 2*large_D*far_cap < one << far_bits
    fraction_certificate(low, high, J, far_bits, far_cap)
    far_block_envelope(primes, low, high)
