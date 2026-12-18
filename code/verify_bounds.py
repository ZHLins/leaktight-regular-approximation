"""Check the integer witnesses of Section 6 and Appendix C, without searching."""

from fractions import Fraction as Q
import json
from pathlib import Path
import sys

LEAN = Path(__file__).resolve().parents[1] / "lean"
SOURCE = (LEAN / "Threshold.lean").read_text(encoding="utf-8")
CUT = Q(30165, 92416)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def vector(name, size, bound):
    rows = (LEAN / "data" / f"{name}.txt").read_text(encoding="ascii").splitlines()
    require(len(rows) == size and all(s.isdigit() for s in rows), f"invalid {name} data")
    values = list(map(int, rows))
    require(max(values) <= bound, f"{name} exceeds its integer bound")
    return values


def array(name):
    # The three explicit Lean arrays use JSON number, boolean and list syntax.
    literal = SOURCE.split("def " + name + " : Array", 1)[1].split(":= #", 1)[1]
    return json.JSONDecoder().raw_decode(literal.lstrip())[0]


def verify_fiber():
    digits = (0, 16, 35)
    c, h = Q(453, 1444), Q(69, 92416)
    require(c + 17 * h == CUT, "wrong three-block cut")
    for word, digit in zip(("BAA", "ABA", "AAB"), digits):
        for z in (0, 1):  # Two points determine the affine map.
            p = c + h * z
            for letter in word:
                p = (64 * p + 3) / 76 if letter == "A" else (1444 * p + 69) / 1536
            require(p == c + h * (2 * z + digit) / 3, f"bad map for {word}")
    words = array("paths")
    require(len(words) == 35, "incomplete fiber")
    for index, word in enumerate(words):
        require(len(word) == 16, f"wrong length for path {index}")
        code = 0
        for i, d in enumerate(word):
            require(type(d) is int and 0 <= d < 3, "invalid three-block letter")
            code = 2 * code + 3**i * digits[d]
        require(31645 + 65536 * index + code == 3**16 * 17, f"bad path {index}")
    return digits


def verify_blocks():
    digits, words = array("digits"), array("blocks")
    require(len(digits) == len(words) == 81, "wrong number of blocks")
    c0 = 1277674627656581120
    den = 19**7 * 384**4
    for i, (digit, word) in enumerate(zip(digits, words)):
        require(type(digit) is int and all(type(b) is bool for b in word), "bad block data")
        require(len(word) == 11 and sum(word) == 4, f"bad counts in block {i}")
        slope, c, d = 1, 0, 1
        for b in word:
            p, q, t = (361, 384, 23) if b else (16, 19, 0)
            slope, c, d = p * slope, p * c + t * d, q * d
        require(d == den and 81 * slope == 19 * d and c - c0 == 69 * digit,
                f"wrong affine map for block {i}")
    require({d % 81 for d in digits} == set(range(81)), "repeated residue")
    digits = sorted(digits)
    require(digits[0] == 0 and digits[-1] == 27452198749419776, "bad endpoints")
    require(all(62 * (b - a) <= 19 * digits[-1] for a, b in zip(digits, digits[1:])),
            "block images do not cover the interval")
    z = Q(7214641061036032, 31)
    v = Q(81 * c0, 62 * den) + Q(81 * 69, den) * z
    require(Q(1, 4) + v / 2 == CUT and 32768 * 62 * z // digits[-1] == 17223,
            "wrong block cut")
    return digits


def verify_lower(name, size, m, q, digits, height, gamma, first, last):
    w = vector(name, size, 10**50)
    require(w[0] == 0 and min(w[first:last + 1]) > 0, f"{name} support")
    # Inverse cell endpoints in cell units have denominator m * height.numerator.
    scale = size * height.denominator
    step = q * height.numerator
    den = m * height.numerator
    for j, weight in enumerate(w):
        if not weight:
            continue
        total = 0
        for d in digits:
            left = j * step - d * scale
            right = left + step
            if 0 <= left and right <= size * den:
                total += min(w[left // den:(right - 1) // den + 1])
        require(gamma.numerator * weight <= gamma.denominator * total,
                f"{name} lower inequality at cell {j}")


def verify_upper():
    size, scale = 16384, 10**9
    u = vector("binary", size, 10**14) + [1]
    maps = ((64, 76, 3, 388611009), (1444, 1536, 69, 711980135))
    for p, q, _, weight in maps:
        require(weight**2 * q**11 >= scale**2 * p**11, "weight underestimates slope")
    for j, value in enumerate(u):
        total = scale
        for p, q, d, weight in maps:
            lo = max(0, (q * j - d * size) // p)
            hi = min(size, (q * (j + 1) - d * size) // p)
            if lo <= hi:
                total += weight * max(u[lo:hi + 1])
        require(total <= scale * value, f"binary upper inequality at cell {j}")


def main():
    three = verify_fiber()
    blocks = verify_blocks()
    print("Verified 35 inverse paths and 81 block maps.")
    verify_lower("interval", 8960, 2, 3, three, Q(35), Q(3999, 2000), 2560, 6144)
    verify_lower("blocks", 32768, 19, 81, blocks, Q(blocks[-1], 62), Q(1899, 100),
                 17223, 17223)
    verify_upper()
    print("Verified both lower inequalities and the uniform upper inequality.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, IndexError, OSError) as exc:
        sys.exit(f"Certificate check failed: {exc}")
