"""Recompute the finite coefficient and margin tables in main.tex."""

from itertools import permutations


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def mobius_row(size):
    result = [1]
    for j in range(1, size):
        result = multiply(result, [size - j, j])
    return result


def eulerian_row(size):
    result = [0] * size
    for word in permutations(range(size)):
        descents = sum(a > b for a, b in zip(word, word[1:]))
        result[descents] += 1
    return result


def product_rows(sizes):
    p = q = [1]
    for size in sizes:
        p = multiply(p, mobius_row(size))
        q = multiply(q, eulerian_row(size))
    return p, q


def nonnegative_half(row):
    assert row == row[::-1]
    assert min(row) >= 0
    return tuple(row[: (len(row) + 1) // 2])


def scaled_difference(sizes, numerator, denominator):
    p, q = product_rows(sizes)
    return [numerator * a - denominator * b for a, b in zip(p, q)]


def main():
    row_bounds = {
        3: (4, 5, (3, 0)),
        4: (3, 7, (11, 1)),
        5: (1, 4, (20, 50, 5)),
        6: (1, 6, (114, 702, 912)),
    }
    for size, (num, den, expected) in row_bounds.items():
        actual = nonnegative_half(scaled_difference([size], num, den))
        assert actual == expected, (size, actual, expected)
        print(f"Row {size}, {num}M - {den}A, coefficients: {actual}")

    seeds = {
        (4, 3, 3): (1, 5, (19, 129, 237, 47)),
        (3, 3, 3, 3, 3): (4, 25, (103, 1100, 4515, 8400, 6030, 1500)),
    }
    for sizes, (num, den, expected) in seeds.items():
        actual = nonnegative_half(scaled_difference(sizes, num, den))
        assert actual == expected, (sizes, actual, expected)
        degree = sum(size - 1 for size in sizes)
        assert degree >= 6 and (degree + 2) * num < 2 * den
        print(f"Seed {sizes}, {num}P - {den}Q, coefficients: {actual}")

    short_cores = {
        (3,): ((1, 1), (0,)),
        (3, 3): ((3, 12, 15), (99, 81)),
        (3, 3, 3): ((7, 48, 123, 157), (1443, 7593, 9520)),
        (3, 3, 3, 3): ((15, 144, 564, 1176, 1467), (12276, 148752, 555588, 769113)),
        (4,): ((5, 15), (150,)),
        (4, 3): ((11, 67, 138), (2971, 9798)),
        (5,): ((23, 128, 203), (11715, 24825)),
        (6,): ((119, 987, 2422), (685951, 3475570)),
    }
    for sizes, (expected_coeffs, expected_margins) in short_cores.items():
        difference = scaled_difference(sizes, 1, 1)
        assert min(difference) > 0
        coeffs = nonnegative_half(difference)
        margins = nonnegative_half([
            b * b - a * c for a, b, c in zip(difference, difference[1:], difference[2:])
        ])
        assert (coeffs, margins) == (expected_coeffs, expected_margins), (sizes, coeffs, margins)
        assert (margins == (0,)) if sizes == (3,) else min(margins) > 0
        print(f"Short core {sizes}, coefficients: {coeffs}, margins: {margins}")

    edge_and_triangle = scaled_difference([2, 3], 1, 1)
    assert edge_and_triangle == [1, 2, 2, 1]
    print("All finite certificates verified.")


if __name__ == "__main__":
    main()
