import PyLean.Registry
import PyLean.CoreLibs.SecretsLib.Model

/-! Registry for Lib/secrets.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.SecretsLib

open PyLean.Registry

private def limits : String :=
  "os.urandom is any function of its argument and the state, which may raise; `_sysrand` is a SystemRandom whose methods are modelled down to it, and the module attributes are not replaced. Scope limits: MemoryError, KeyboardInterrupt. Difftest: difftest/corelibs_secrets_diff.py, with a scripted os.urandom."

def entries : List Entry := [
  { id := "secrets-randbelow", pyFile := "Lib/secrets.py"
    pyFns := ["randbelow"]
    statement := "None is TypeError \"'<=' not supported between instances of 'NoneType' and 'int'\" and an int up to 0 ValueError 'Upper bound must be positive.', both without a draw. For an int n > 0, with k its bit length, os.urandom is asked for (k + 7) // 8 bytes, and the top k bits of these, read big-endian, are the result if below n; else it is asked again. Its exception passes on. Any other object: the truth of `n <= 0`, whose exception passes on, chooses between the same ValueError and _sysrand._randbelow(n). Exact; three wrong functions are refuted (0 allowed; one draw modulo n; n itself possible)."
    source := "Lib/secrets.py:25-29; Lib/random.py:245-252,910-916", status := .proven
    prop := ``BelowRow, thm := some ``belowRow_proven
    notes := "`fuel` bounds the number of draws and is a parameter: a source that never gives a number below n makes the function loop. What _randbelow does with an object that is not an int is a parameter too. " ++ limits },
  { id := "secrets-token-bytes", pyFile := "Lib/secrets.py"
    pyFns := ["token_bytes"]
    statement := "os.urandom is asked once, for 32 bytes if nbytes is None and else for nbytes itself, 0 included, and its result or exception is the outcome. Exact; three wrong functions are refuted (16 bytes by default; `nbytes or 32`; asked twice)."
    source := "Lib/secrets.py:33-45; Lib/random.py:918-922", status := .proven
    prop := ``BytesRow, thm := some ``bytesRow_proven, notes := limits },
  { id := "secrets-token-hex", pyFile := "Lib/secrets.py"
    pyFns := ["token_hex"]
    statement := "The bytes of token_bytes(nbytes), or its exception; then the text with two digits of 0-9a-f for each byte, the high half first. Exact; three wrong functions are refuted (nbytes counts the characters; upper case; low half first)."
    source := "Lib/secrets.py:47-58", status := .proven
    prop := ``HexRow, thm := some ``hexRow_proven, notes := limits },
  { id := "secrets-token-urlsafe", pyFile := "Lib/secrets.py"
    pyFns := ["token_urlsafe"]
    statement := "The bytes of token_bytes(nbytes), or its exception; then their Base64 in the alphabet A-Za-z0-9-_ without padding. The model encodes with padding, strips '=' on the right and decodes as ASCII, which never fails. Exact, for a source that gives bytes; three wrong functions are refuted (with padding; '+' and '/'; hexadecimal)."
    source := "Lib/secrets.py:60-71; Lib/base64.py:155-165", status := .proven
    prop := ``UrlsafeRow, thm := some ``urlsafeRow_proven
    notes := "The hypothesis, that os.urandom gives ints below 256, is the type invariant of bytes. " ++ limits },
  { id := "secrets-token-law", pyFile := "Lib/secrets.py"
    pyFns := ["token_bytes", "token_hex", "token_urlsafe"]
    statement := "What the docstrings promise, when os.urandom(n) gives n bytes for each n from 0: for None (m = 32) or an int m from 0, token_bytes gives m bytes; token_hex, from the same state, 2 * m characters of 0-9a-f; token_urlsafe ceil(4 * m / 3) characters of A-Za-z0-9-_; and reading either text back gives exactly the m bytes, so no randomness is lost."
    source := "Lib/secrets.py:33-71", status := .proven
    prop := ``TokenLaw, thm := some ``tokenLaw_proven, notes := limits },
  { id := "secrets-below-law", pyFile := "Lib/secrets.py"
    pyFns := ["randbelow"]
    statement := "For an int n > 0 there is k with n < 2**k <= 2 * n such that, whatever the draws of getrandbits(k) are, a result of randbelow(n) is the first draw below n, unchanged. So it lies in [0, n), at least half of the 2**k values of a draw are taken, and no value is favoured over another."
    source := "Lib/secrets.py:25-29; Lib/random.py:245-252", status := .proven
    prop := ``BelowLaw, thm := some ``belowLaw_proven
    notes := "The draws are any sequence of numbers below 2**k; probability itself is not modelled. " ++ limits }
]

end PyLean.CoreLibs.SecretsLib
