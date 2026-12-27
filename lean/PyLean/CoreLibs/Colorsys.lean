import PyLean.Registry
import PyLean.CoreLibs.Colorsys.HlsRange

/-! Registry for Lib/colorsys.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.Colorsys

open PyLean.Registry

private def limits : String :=
  "The arguments are any objects: each arithmetic operation, comparison and int() may change the state, raise and give any object. In the world of floats these are the exact binary64 operations of lean/PyLean/Binary64, with ZeroDivisionError; ints, floats and scripted objects are mixed in difftest/corelibs_colorsys_diff.py, which compares results by their bits. Scope limits: the truth of a comparison is taken together with it; MemoryError; the module's constants are not replaced."

def entries : List Entry := [
  { id := "colorsys-rgb-to-yiq", pyFile := "Lib/colorsys.py"
    pyFns := ["rgb_to_yiq"]
    statement := "For any objects: the operations of 0.30*r + 0.59*g + 0.11*b, 0.74*(r-y) - 0.27*(b-y) and 0.48*(r-y) + 0.41*(b-y) in the order of Python's evaluation, the first exception ending the call, and the triple of the three results. Exact; three wrong functions are refuted."
    source := "Lib/colorsys.py:40-44", status := .proven
    prop := ``YiqRow, thm := some ``yiqRow_proven, notes := limits },
  { id := "colorsys-yiq-to-rgb", pyFile := "Lib/colorsys.py"
    pyFns := ["yiq_to_rgb"]
    statement := "For any objects: the three linear forms of y, i and q with the constants of the source, all before any test; then r, g and b are each replaced by 0.0 if below it, in this order, and then each by 1.0 if above it. The first exception ends the call. Exact; three wrong functions are refuted."
    source := "Lib/colorsys.py:46-67", status := .proven
    prop := ``RgbRow, thm := some ``rgbRow_proven, notes := limits },
  { id := "colorsys-rgb-to-hls", pyFile := "Lib/colorsys.py"
    pyFns := ["rgb_to_hls"]
    statement := "For any objects: max and min of the three by `>` and `<`; their sum and difference, l the half of the sum; (0.0, l, 0.0) if min == max; else s by `l <= 0.5`, with the divisor 2.0-maxc-minc above it, the three distances, and h from the case r == maxc, g == maxc or neither, as (h/6.0) % 1.0. Operations in the order of the source, the first exception ending the call. Exact; three wrong functions are refuted, one with 2.0-sumc of before gh-106498, one with C's fmod."
    source := "Lib/colorsys.py:75-97", status := .proven
    prop := ``HlsRow, thm := some ``hlsRow_proven, notes := limits },
  { id := "colorsys-hls-to-rgb", pyFile := "Lib/colorsys.py"
    pyFns := ["hls_to_rgb"]
    statement := "For any objects: (l, l, l) if s == 0.0; else m2 by `l <= 0.5`, m1 = 2.0*l - m2, and _v at h+1/3, h and h-1/3, each sum just before its call. The first exception ends the call. Exact; three wrong functions are refuted."
    source := "Lib/colorsys.py:99-107", status := .proven
    prop := ``FromHlsRow, thm := some ``fromHlsRow_proven, notes := limits },
  { id := "colorsys-v", pyFile := "Lib/colorsys.py"
    pyFns := ["_v"]
    statement := "For any objects: hue % 1.0, compared with 1/6, 0.5 and 2/3 in turn until one is above it: the rising line from m1, m2, the falling line, or m1. The first exception ends the call. Exact; three wrong functions are refuted."
    source := "Lib/colorsys.py:109-117", status := .proven
    prop := ``VRow, thm := some ``vRow_proven, notes := limits },
  { id := "colorsys-rgb-to-hsv", pyFile := "Lib/colorsys.py"
    pyFns := ["rgb_to_hsv"]
    statement := "For any objects: max and min of the three by `>` and `<`; the difference; (0.0, 0.0, max) if min == max; else s = difference / max, the three distances, and h as in rgb_to_hls. Operations in the order of the source, the first exception ending the call. Exact; three wrong functions are refuted."
    source := "Lib/colorsys.py:125-143", status := .proven
    prop := ``HsvRow, thm := some ``hsvRow_proven, notes := limits },
  { id := "colorsys-hsv-to-rgb", pyFile := "Lib/colorsys.py"
    pyFns := ["hsv_to_rgb"]
    statement := "For any objects: (v, v, v) if s == 0.0; else i = int(h*6.0), which truncates and is ValueError for NaN and OverflowError for an infinity, f, p, q and t, and the triple of the sector i % 6. The first exception ends the call. Exact; three wrong functions are refuted."
    source := "Lib/colorsys.py:145-165", status := .proven
    prop := ``FromHsvRow, thm := some ``fromHsvRow_proven, notes := limits },
  { id := "colorsys-ranges", pyFile := "Lib/colorsys.py"
    pyFns := ["rgb_to_hsv", "rgb_to_hls", "hsv_to_rgb", "yiq_to_rgb"]
    statement := "The documented range, with the rounding of every operation: for three floats from 0.0 to 1.0, rgb_to_hsv, rgb_to_hls and hsv_to_rgb raise nothing, so no division is by zero, and give three floats from 0.0 to 1.0; v of rgb_to_hsv is one of the three arguments and none is above it. yiq_to_rgb raises nothing for any floats at all, and each result is from 0.0 to 1.0 or NaN."
    source := "Lib/colorsys.py:46-97,125-165; docs: colorsys, 'the coordinates are all between 0 and 1'", status := .proven
    prop := ``Ranges, thm := some ``ranges_proven
    notes := "i and q of rgb_to_yiq may be negative, as documented, so it is not in the statement. " ++ limits },
  { id := "colorsys-hls-to-rgb-range", pyFile := "Lib/colorsys.py"
    pyFns := ["hls_to_rgb"]
    statement := "The documented range, with the rounding of every operation: for three floats from 0.0 to 1.0, hls_to_rgb raises nothing and gives three floats from 0.0 to 1.0. In l+s-(l*s) and in the last sum of _v the exact value can be above 1.0 before it is rounded, but by at most 2**-53, and the tie goes to 1.0."
    source := "Lib/colorsys.py:99-117; docs: colorsys, 'the coordinates are all between 0 and 1'", status := .proven
    prop := ``HlsRange, thm := some ``hlsRange_proven, notes := limits },
  { id := "colorsys-greys", pyFile := "Lib/colorsys.py"
    pyFns := ["rgb_to_hsv", "hsv_to_rgb", "rgb_to_hls", "hls_to_rgb"]
    statement := "Greys come back bit for bit: rgb_to_hsv(v, v, v) is (0.0, 0.0, v) and hsv_to_rgb of that is (v, v, v), for every float but NaN, infinities and -0.0 included; rgb_to_hls(v, v, v) is (0.0, v, 0.0) and hls_to_rgb of that is (v, v, v), for every float from 0.0 to 1.0."
    source := "Lib/colorsys.py:75-107,125-165", status := .proven
    prop := ``Greys, thm := some ``greys_proven, notes := limits }
]

end PyLean.CoreLibs.Colorsys
