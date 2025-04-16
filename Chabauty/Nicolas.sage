load("basicfunctions.sage")

N = 13
p = 5
eps = 2

div, mu, genpoly = generating_set(-11, -19, N, p, eps)


def point_to_coords(P, FF_variable):
    """Return affine coordinates [x, y] of the point P"""
    x_str = str(P[0]/P[2]).replace("zz", FF_variable)
    y_str = str(P[1]/P[2]).replace("zz", FF_variable)
    return f"[{x_str}, {y_str}]"


def divisor_to_string(divisor, j_variable, FF_variable):
    terms = []
    for entry in divisor:
        minpoly_j, E, P, Q, mult = entry
        minpoly_str = str(minpoly_j).replace("j", j_variable)
        a4 = str(E.a4()).replace("zz", FF_variable)
        a6 = str(E.a6()).replace("zz", FF_variable)
        P_coords = point_to_coords(P, FF_variable)
        Q_coords = point_to_coords(Q, FF_variable)
        pt_str = f"[{minpoly_str}, {a4}, {a6}, {P_coords}, {Q_coords}]"
        term_str = f"{pt_str}, {mult}"
        terms.append(term_str)
    return "[ " + "; ".join(terms) + " ]"

# Variable names for the various polynomials
j_variable = "j"
FF_variable = "z"
gen_variable = "z"

with open("generators.out", "w") as f:
    f.write("{")
    f.write(f"N = {N};\n")
    f.write(f"p = {p};\n")
    f.write(f"eps = {eps};\n")
    f.write(f"mu = {str(mu).replace('zz', FF_variable)};\n")
    f.write(f"zN = {str(1/mu).replace('zz', FF_variable)};\n")
    f.write(f"T = {str(genpoly).replace('x', gen_variable)};\n")

    div_strings = [divisor_to_string(d, j_variable, FF_variable) for d in div]
    f.write("divs = [\n")
    for i, d_str in enumerate(div_strings):
        if i < len(div_strings) - 1:
            f.write(f"  {d_str},\n")
        else:
            f.write(f"  {d_str}\n")
    f.write("];\n")
    f.write("}")
    
