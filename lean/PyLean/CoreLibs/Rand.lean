import PyLean.Registry
import PyLean.CoreLibs.Rand.Diff
import PyLean.CoreLibs.Rand.MtProps
import PyLean.CoreLibs.Rand.ExactProps
import PyLean.CoreLibs.Rand.CountsProps
import PyLean.CoreLibs.Rand.SeedProps
import PyLean.CoreLibs.Rand.DistProps
import PyLean.CoreLibs.Rand.SystemProps
import PyLean.CoreLibs.Rand.OpenProps
import PyLean.CoreLibs.Rand.DistFormula
import PyLean.CoreLibs.Rand.SystemF64
import PyLean.CoreLibs.Rand.ExactStream
import PyLean.CoreLibs.Rand.SeedExact
import PyLean.CoreLibs.Rand.DistSupport
import PyLean.CoreLibs.Rand.MtEntries
import PyLean.CoreLibs.Rand.ParseArgs
import PyLean.CoreLibs.Rand.Mend
import PyLean.CoreLibs.Rand.MainCli

/-! Registry for the `Rand` area of CoreLibs: Lib/random.py, Modules/_randommodule.c, CPython 3.15.2. -/

namespace PyLean.CoreLibs.Rand

open PyLean.Registry

def entries : List Entry := mtEntries ++ [
  /- The C core -/
  { id := "rand-genrand-in-bounds", pyFile := "Modules/_randommodule.c"
    pyFns := ["genrand_uint32"]
    statement := "From any valid state genrand_uint32 reads a slot below N after its refill test, keeps N words, and leaves 1 <= index <= N."
    source := "invariant: no out-of-bounds read", status := .proven
    prop := ``GenrandInBounds, thm := some ``genrandInBounds_proven },
  { id := "rand-genrand-twist-recurrence", pyFile := "Modules/_randommodule.c"
    pyFns := ["genrand_uint32"]
    statement := "The in-place refill loops compute the MT19937 recurrence on all N words, including the slots that read already-updated words."
    source := "Matsumoto and Nishimura's definition, as cited at _randommodule.c:3-5", status := .proven
    prop := ``TwistRecurrence, thm := some ``twistRecurrence_proven },
  { id := "rand-random-exact-rational", pyFile := "Modules/_randommodule.c"
    pyFns := ["_random_Random_random_impl"]
    statement := "random() is the exact rational (a*67108864+b)/2**53 from two consecutive words, with numerator below 2**53, in [0, 1)."
    source := "_randommodule.c:168-175; random() docstring", status := .proven
    prop := ``RandomIsExactRational, thm := some ``randomIsExactRational_proven },
  { id := "rand-init-genrand-recurrence", pyFile := "Modules/_randommodule.c"
    pyFns := ["init_genrand"]
    statement := "init_genrand writes mt[0] = s and mt[i] = 1812433253 * (mt[i-1] ^ (mt[i-1] >> 30)) + i for every i, and sets index = N."
    source := "_randommodule.c:195-214", status := .proven
    prop := ``InitGenrandRecurrence, thm := some ``initGenrandRecurrence_proven },
  { id := "rand-init-by-array-complete", pyFile := "Modules/_randommodule.c"
    pyFns := ["init_by_array"]
    statement := "init_by_array's result depends on the key alone, is valid with index = N, and has mt[0] = 0x80000000, so seeding never reaches the all-zero state."
    source := "_randommodule.c:243 comment", status := .proven
    prop := ``InitByArrayComplete, thm := some ``initByArrayComplete_proven },
  { id := "rand-seed-key-words", pyFile := "Modules/_randommodule.c"
    pyFns := ["random_seed"]
    statement := "Splitting a non-negative int into 32-bit words loses nothing: the key reads back as the int, has at least one word, and different ints give different keys."
    source := "Lib/random.py:137 'all bits are used'", status := .proven
    prop := ``SeedKeyWords, thm := some ``seedKeyWords_proven },
  { id := "rand-seed-arg-kinds", pyFile := "Modules/_randommodule.c"
    pyFns := ["random_seed"]
    statement := "random_seed uses abs(n) for an int and for an int subclass (without its __abs__), (size_t)hash(x) for anything else, and an unhashable object raises TypeError."
    source := "_randommodule.c:316-333", status := .proven
    prop := ``SeedArgKinds, thm := some ``seedArgKinds_proven },
  { id := "rand-seed-none", pyFile := "Modules/_randommodule.c"
    pyFns := ["random_seed", "random_seed_urandom", "random_seed_time_pid"]
    statement := "seed(None) uses the OS key when there is one, else the time-and-pid key, and either way gives a valid state; NULL behaves as None."
    source := "_randommodule.c:303-314", status := .proven
    prop := ``SeedNone, thm := some ``seedNone_proven },
  { id := "rand-seed-time-words", pyFile := "Modules/_randommodule.c"
    pyFns := ["random_seed_time_pid"]
    statement := "The two key words made from a PyTime_t, read back as an unsigned integer, equal the time modulo 2**64, for negative times too."
    source := "invariant: no bits of the clock are lost", status := .proven
    prop := ``TimeWordsExact, thm := some ``timeWordsExact_proven },
  { id := "rand-seed-independent-of-state", pyFile := "Modules/_randommodule.c"
    pyFns := ["random_seed", "_random_Random_seed_impl", "random_init_impl"]
    statement := "seed(x) on any instance and _random.Random(x) give the same state or the same exception: no old state survives."
    source := "bpo-42008, test_bug_42008", status := .proven
    prop := ``SeedIndependentOfState, thm := some ``seedIndependentOfState_proven },
  { id := "rand-new-instance-produces-randomness", pyFile := "Modules/_randommodule.c"
    pyFns := ["random_init_impl", "genrand_uint32"]
    statement := "However an instance is created, its stream contains a non-zero word."
    source := "Lib/random.py:103-115 (subclassing Random); behaviour before 3.11", status := .refuted
    prop := ``NewInstanceProducesRandomness, thm := some ``newInstanceProducesRandomness_refuted
    bug := some "corelibs-random-unseeded-subclass"
    notes := "tp_new does not seed since bpo-44260, so a subclass __init__ that skips super().__init__() stays on the all-zero fixed point: random() is 0.0 forever." },
  { id := "rand-c-state-round-trip", pyFile := "Modules/_randommodule.c"
    pyFns := ["_random_Random_getstate_impl", "_random_Random_setstate_impl"]
    statement := "getstate gives N+1 values in [0, 2**32), and setstate restores exactly the state it was read from, at any point of the stream."
    source := "getstate/setstate docstrings", status := .proven
    prop := ``CStateRoundTrip, thm := some ``cStateRoundTrip_proven },
  { id := "rand-c-setstate-validates", pyFile := "Modules/_randommodule.c"
    pyFns := ["_random_Random_setstate_impl"]
    statement := "Anything setstate accepts is a valid state with 0 <= index <= N whose words are the elements truncated to uint32_t; a non-tuple or a wrong size raises."
    source := "bpo-29960, _randommodule.c:463-487", status := .proven
    prop := ``CSetstateValidates, thm := some ``cSetstateValidates_proven
    notes := "Elements up to 2**64 - 1 are accepted and truncated: this describes the behaviour, it is not reported." },
  { id := "rand-getrandbits-bound", pyFile := "Modules/_randommodule.c"
    pyFns := ["_random_Random_getrandbits_impl"]
    statement := "getrandbits(k) < 2**k on all three paths, for every allocator."
    source := "getrandbits docstring: 'an int with k random bits'", status := .proven
    prop := ``GetrandbitsBound, thm := some ``getrandbitsBound_proven },
  { id := "rand-getrandbits-words", pyFile := "Modules/_randommodule.c"
    pyFns := ["_random_Random_getrandbits_impl"]
    statement := "For 0 < k < 2**64: the size check at :521 cannot fire, the k <= 32 fast path equals the word loop, a failed malloc raises MemoryError before any draw, and otherwise exactly (k-1)//32+1 words are used."
    source := "invariant: fast path agrees with slow path", status := .proven
    prop := ``GetrandbitsWords, thm := some ``getrandbitsWords_proven },
  { id := "rand-getrandbits-recursive", pyFile := "Modules/_randommodule.c"
    pyFns := ["_random_Random_getrandbits_impl"]
    statement := "getrandbits(k) for k > 32 is getrandbits(32) + 2**32 * getrandbits(k - 32) on the following state, and getrandbits(32*w) is the next w words, least significant first."
    source := "_randommodule.c:532-533", status := .proven
    prop := ``GetrandbitsRecursive, thm := some ``getrandbitsRecursive_proven },
  { id := "rand-getrandbits-arg-errors", pyFile := "Modules/_randommodule.c"
    pyFns := ["_random_Random_getrandbits_impl"]
    statement := "getrandbits raises ValueError for k < 0, OverflowError for k >= 2**64 and TypeError for a non-index, before any draw; a bool counts as 0 or 1 and k = 0 draws nothing."
    source := "Doc/library/random.rst getrandbits", status := .proven
    prop := ``GetrandbitsArgErrors, thm := some ``getrandbitsArgErrors_proven },
  { id := "rand-random-valid-generator", pyFile := "Lib/random.py"
    pyFns := ["_random_Random_random_impl", "_random_Random_getrandbits_impl"]
    statement := "Random meets the getrandbits contract for every allocator and random() advances the stream by exactly two words."
    source := "Lib/random.py:277-282", status := .proven
    prop := ``MtGenValid, thm := some ``mtGenValid_proven },

  /- `seed`, state and pickling -/
  { id := "rand-init-matches-seed", pyFile := "Lib/random.py"
    pyFns := ["Random.__init__", "Random.seed"]
    statement := "Random(x) gives the same object, or the same exception, as seed(x) on any existing instance."
    source := "Random.__init__ docstring", status := .proven
    prop := ``InitMatchesSeed, thm := some ``initMatchesSeed_proven },
  { id := "rand-seed-str-bytes-agree", pyFile := "Lib/random.py"
    pyFns := ["Random.seed"]
    statement := "Under version 2 a str seeds like its UTF-8 bytes, and bytes like the equal bytearray."
    source := "invariant: str vs bytes", status := .proven
    prop := ``SeedStrBytesAgree, thm := some ``seedStrBytesAgree_proven },
  { id := "rand-seed-v2-all-bits", pyFile := "Lib/random.py"
    pyFns := ["Random.seed"]
    statement := "The int built from a version 2 seed holds the seed in its upper bits and the 512-bit SHA-512 digest below them."
    source := "Lib/random.py:139 'all of the bits are used'", status := .proven
    prop := ``SeedV2AllBits, thm := some ``seedV2AllBits_proven },
  { id := "rand-seed-v1-hash", pyFile := "Lib/random.py"
    pyFns := ["Random.seed"]
    statement := "The version 1 hash is a non-negative 64-bit int, so the x == -1 branch is dead, and str and latin-1 bytes agree."
    source := "Lib/random.py:146-152", status := .proven
    prop := ``SeedV1Hash, thm := some ``seedV1Hash_proven },
  { id := "rand-seed-unsupported-type", pyFile := "Lib/random.py"
    pyFns := ["Random.seed"]
    statement := "Any other seed type raises the documented TypeError for every version, and changes nothing."
    source := "Random.seed docstring; Lib/random.py:169-171", status := .proven
    prop := ``SeedUnsupportedType, thm := some ``seedUnsupportedType_proven },
  { id := "rand-seed-all-or-nothing", pyFile := "Lib/random.py"
    pyFns := ["Random.seed"]
    statement := "seed clears gauss_next when it succeeds and changes nothing when it raises."
    source := "test_seed_when_randomness_source_not_found area; Lib/random.py:173-174", status := .proven
    prop := ``SeedAllOrNothing, thm := some ``seedAllOrNothing_proven },
  { id := "rand-state-round-trip", pyFile := "Lib/random.py"
    pyFns := ["Random.getstate", "Random.setstate"]
    statement := "setstate(getstate()) restores the object exactly from any object, at any point of the stream, including gauss_next."
    source := "Random.getstate docstring", status := .proven
    prop := ``StateRoundTrip, thm := some ``stateRoundTrip_proven },
  { id := "rand-setstate-keeps-core", pyFile := "Lib/random.py"
    pyFns := ["Random.setstate"]
    statement := "A setstate that raises leaves the generator state unchanged."
    source := "bpo-29960", status := .proven
    prop := ``SetstateFailureKeepsCore, thm := some ``setstateFailureKeepsCore_proven },
  { id := "rand-setstate-atomic", pyFile := "Lib/random.py"
    pyFns := ["Random.setstate"]
    statement := "A setstate that raises leaves the whole object unchanged, gauss_next included."
    source := "bpo-29960 (the C part was made atomic for this reason)", status := .refuted
    prop := ``SetstateAtomic, thm := some ``setstateAtomic_refuted
    bug := some "corelibs-random-setstate-gauss-next"
    notes := "Lib/random.py:184 assigns self.gauss_next while unpacking, before the C call validates the state." },
  { id := "rand-setstate-versions", pyFile := "Lib/random.py"
    pyFns := ["Random.setstate", "Random.__setstate__"]
    statement := "A version 2 state equals the version 3 state reduced modulo 2**32; another version raises ValueError naming it; a wrong length fails to unpack; __setstate__ is setstate."
    source := "Lib/random.py:186-200", status := .proven
    prop := ``SetstateVersions, thm := some ``setstateVersions_proven },
  { id := "rand-pickle-round-trip", pyFile := "Lib/random.py"
    pyFns := ["Random.__reduce__", "Random.__getstate__", "Random.__setstate__"]
    statement := "Unpickling what __reduce__ gives restores the object exactly, whatever entropy the fresh instance read."
    source := "pickle support, Lib/random.py:208-220", status := .proven
    prop := ``PickleRoundTrip, thm := some ``pickleRoundTrip_proven },

  /- Integers and sequences -/
  { id := "rand-randbelow-in-range", pyFile := "Lib/random.py"
    pyFns := ["Random._randbelow_with_getrandbits"]
    statement := "For every n > 0 and generator, _randbelow_with_getrandbits(n) returns a value in [0, n), and each draw is below 2*n."
    source := "docstring, Lib/random.py:246", status := .proven
    prop := ``RandbelowInRange, thm := some ``randbelowInRange_proven,
    notes := "Termination of the loop depends on the generator and is not claimed." },
  { id := "rand-randbelow-without-in-range", pyFile := "Lib/random.py"
    pyFns := ["Random._randbelow_without_getrandbits"]
    statement := "For 0 < n < 2**53, _randbelow_without_getrandbits(n) returns a value in [0, n)."
    source := "docstring, Lib/random.py:255", status := .proven
    prop := ``RandbelowWithoutInRange, thm := some ``randbelowWithoutInRange_proven },
  { id := "rand-randbytes-spec", pyFile := "Lib/random.py"
    pyFns := ["Random.randbytes"]
    statement := "randbytes(n) gives n bytes, which are getrandbits(8*n) little-endian from the same draw; to_bytes cannot overflow."
    source := "docstring; Doc/library/random.rst randbytes", status := .proven
    prop := ``RandbytesSpec, thm := some ``randbytesSpec_proven },
  { id := "rand-randrange-is-range-choice", pyFile := "Lib/random.py"
    pyFns := ["Random.randrange"]
    statement := "With L = len(range(a, b, c)): if L > 0, randrange(a, b, c) is one _randbelow(L) and range(a, b, c)[that]; if L = 0 it raises ValueError without a draw."
    source := "docstring, Lib/random.py:297", status := .proven
    prop := ``RandrangeIsRangeChoice, thm := some ``randrangeIsRangeChoice_proven },
  { id := "rand-randrange-bounds", pyFile := "Lib/random.py"
    pyFns := ["Random.randrange"]
    statement := "randrange(a) is in [0, a), and randrange(a, b, c) is a + k*c for a k >= 0 strictly before b in the direction of c, with c != 0."
    source := "docstring", status := .proven
    prop := ``RandrangeBounds, thm := some ``randrangeBounds_proven },
  { id := "rand-randrange-arg-errors", pyFile := "Lib/random.py"
    pyFns := ["Random.randrange"]
    statement := "A non-integer start, a step without stop, and randrange(a) with a <= 0 raise the source's exceptions before any draw."
    source := "Lib/random.py:304-312", status := .proven
    prop := ``RandrangeArgErrors, thm := some ``randrangeArgErrors_proven },
  { id := "rand-randint-spec", pyFile := "Lib/random.py"
    pyFns := ["Random.randint"]
    statement := "randint(a, b) equals randrange(a, b+1) for a <= b and lies in [a, b]; for b < a it raises ValueError without a draw."
    source := "Doc/library/random.rst randint", status := .proven
    prop := ``RandintSpec, thm := some ``randintSpec_proven },
  { id := "rand-choice-spec", pyFile := "Lib/random.py"
    pyFns := ["Random.choice"]
    statement := "choice on an empty sequence raises IndexError before any draw; otherwise the result is seq[j] for j in range, an element for a list."
    source := "docstring", status := .proven
    prop := ``ChoiceSpec, thm := some ``choiceSpec_proven },
  { id := "rand-shuffle-permutation", pyFile := "Lib/random.py"
    pyFns := ["Random.shuffle"]
    statement := "shuffle permutes the list; if _randbelow meets its contract and does not raise, shuffle cannot raise."
    source := "docstring", status := .proven
    prop := ``ShuffleSpec, thm := some ``shuffleSpec_proven },
  { id := "rand-shuffle-immutable", pyFile := "Lib/random.py"
    pyFns := ["Random.shuffle"]
    statement := "An immutable sequence of at least two items raises TypeError after one draw; a shorter one is left alone."
    source := "Lib/random.py:360-363", status := .proven
    prop := ``ShuffleImmutable, thm := some ``shuffleImmutable_proven },
  { id := "rand-sample-distinct-positions", pyFile := "Lib/random.py"
    pyFns := ["Random.sample"]
    statement := "sample(p, k) on a list returns k items from k distinct positions of p, in the pool branch and in the set branch."
    source := "docstring, Lib/random.py:366-376", status := .proven
    prop := ``SampleDistinctPositions, thm := some ``sampleDistinctPositions_proven },
  { id := "rand-sample-arg-errors", pyFile := "Lib/random.py"
    pyFns := ["Random.sample"]
    statement := "A non-sequence, k outside [0, n] and a wrong number of counts raise the source's exceptions before any draw."
    source := "Lib/random.py:418-436", status := .proven
    prop := ``SampleArgErrors, thm := some ``sampleArgErrors_proven },
  { id := "rand-sample-counts-equivalent", pyFile := "Lib/random.py"
    pyFns := ["Random.sample"]
    statement := "For non-negative counts, sample(p, k, counts=c) equals sample(expanded, k) with the same draws, value or exception."
    source := "docstring, Lib/random.py:378-385", status := .proven
    prop := ``SampleCountsEquivalent, thm := some ``sampleCountsEquivalent_proven },
  { id := "rand-sample-rejects-negative-counts", pyFile := "Lib/random.py"
    pyFns := ["Random.sample"]
    statement := "sample raises ValueError when a count is negative."
    source := "the message 'Counts must be non-negative', Lib/random.py:430", status := .refuted
    prop := ``SampleRejectsNegativeCounts, thm := some ``sampleRejectsNegativeCounts_refuted
    bug := some "corelibs-random-sample-negative-counts"
    notes := "Only the total is checked." },

  { id := "rand-choices-spec", pyFile := "Lib/random.py"
    pyFns := ["Random.choices"]
    statement := "choices returns k items (none for k <= 0), each population[j] for some j, using exactly k calls of random(), weighted or not; both weights and cum_weights, or a wrong number of them, raise before any draw."
    source := "docstring, Lib/random.py:461-465; Lib/random.py:483-486", status := .proven
    prop := ``ChoicesSpec, thm := some ``choicesSpec_proven },

  /- Distributions -/
  { id := "rand-one-draw", pyFile := "Lib/random.py"
    pyFns := ["Random.uniform", "Random.triangular", "Random.expovariate", "Random.paretovariate", "Random.weibullvariate"]
    statement := "uniform, triangular, expovariate, paretovariate and weibullvariate use exactly one random() on every path that returns."
    source := "Lib/random.py:277-282", status := .proven
    prop := ``OneDraw, thm := some ``oneDraw_proven },
  { id := "rand-gauss-draws", pyFile := "Lib/random.py"
    pyFns := ["Random.gauss"]
    statement := "gauss draws twice and stores a value when gauss_next is empty, and otherwise draws nothing and empties it."
    source := "Lib/random.py:584-593", status := .proven
    prop := ``GaussDraws, thm := some ``gaussDraws_proven },
  { id := "rand-rejection-draws", pyFile := "Lib/random.py"
    pyFns := ["Random.normalvariate", "Random.lognormvariate", "Random.vonmisesvariate", "Random.gammavariate", "Random.betavariate"]
    statement := "The rejection samplers use a whole number of random() calls of the shape the source fixes for each branch."
    source := "Lib/random.py:277-282", status := .proven
    prop := ``RejectionDraws, thm := some ``rejectionDraws_proven },
  { id := "rand-gamma-checks-first", pyFile := "Lib/random.py"
    pyFns := ["Random.gammavariate"]
    statement := "gammavariate with alpha <= 0 or beta <= 0 raises ValueError before any draw."
    source := "Doc/library/random.rst gammavariate", status := .proven
    prop := ``GammaChecksFirst, thm := some ``gammaChecksFirst_proven },
  { id := "rand-gamma-exits", pyFile := "Lib/random.py"
    pyFns := ["Random.gammavariate"]
    statement := "Over binary64, with any C library where exp(NaN) is NaN, every gammavariate call raises or leaves its loop for some sequence of draws."
    source := "invariant: no hang", status := .refuted
    prop := ``GammaExitsForSomeDraws, thm := some ``gammaExitsForSomeDraws_refuted
    bug := some "corelibs-random-nan-parameters"
    notes := "alpha = nan passes alpha <= 0.0 and no draw leaves the loop." },
  { id := "rand-vonmises-exits", pyFile := "Lib/random.py"
    pyFns := ["Random.vonmisesvariate"]
    statement := "Over binary64, with any C library where exp(NaN) is NaN, every vonmisesvariate call raises or leaves its loop for some sequence of draws."
    source := "invariant: no hang; python/cpython#61343", status := .refuted
    prop := ``VonmisesExitsForSomeDraws, thm := some ``vonmisesExitsForSomeDraws_refuted
    bug := some "corelibs-random-nan-parameters" },
  { id := "rand-binomial-edges", pyFile := "Lib/random.py"
    pyFns := ["Random.binomialvariate"]
    statement := "binomialvariate raises for n < 0, returns 0 and n without a draw for p == 0.0 and p == 1.0, draws once for n == 1, and uses a whole number of draws otherwise."
    source := "docstring, Lib/random.py:811-825", status := .proven
    prop := ``BinomialEdges, thm := some ``binomialEdges_proven },
  { id := "rand-binomial-rejects-nan", pyFile := "Lib/random.py"
    pyFns := ["Random.binomialvariate"]
    statement := "Over binary64, a NaN p raises the ValueError for p outside [0, 1]."
    source := "Lib/random.py:819", status := .refuted
    prop := ``BinomialRejectsNaN, thm := some ``binomialRejectsNaN_refuted
    bug := some "corelibs-random-nan-parameters"
    notes := "AssertionError for n != 1, the value 0 for n == 1." },

  /- `SystemRandom`, subclasses, the command line -/
  { id := "rand-sysrandom-getrandbits", pyFile := "Lib/random.py"
    pyFns := ["SystemRandom.getrandbits"]
    statement := "SystemRandom.getrandbits(k) < 2**k and k < 0 raises ValueError, so SystemRandom is a valid core generator."
    source := "docstring, Lib/random.py:911", status := .proven
    prop := ``SysGetrandbitsBound, thm := some ``sysGetrandbitsBound_proven },
  { id := "rand-init-subclass-pick", pyFile := "Lib/random.py"
    pyFns := ["Random.__init_subclass__"]
    statement := "The first class in the MRO defining one of _randbelow, getrandbits, random decides, in that order within a class; an MRO containing Random always gets an answer."
    source := "docstring, Lib/random.py:226-231", status := .proven
    prop := ``InitSubclassPick, thm := some ``initSubclassPick_proven },
  { id := "rand-main-positional-matches-option", pyFile := "Lib/random.py"
    pyFns := ["main"]
    statement := "python -m random N behaves as python -m random --integer N for every integer N."
    source := "help text, Lib/random.py:1041 'integer: same as `--integer`'", status := .refuted
    prop := ``MainPositionalMatchesOption, thm := some ``mainPositionalMatchesOption_refuted
    bug := some "corelibs-random-cli-positional-int-fallback"
    notes := "N < 1: the except ValueError meant for int(val) also catches randint's, and float(val) runs on the int." },
  { id := "rand-main-positional-positive", pyFile := "Lib/random.py"
    pyFns := ["main"]
    statement := "For N >= 1 the positional form and --integer are the same call, with a result in [1, N]."
    source := "help text, narrowed as the refuted entry shows", status := .proven
    prop := ``MainPositionalPositive, thm := some ``mainPositionalPositive_proven },
  { id := "rand-main-choices", pyFile := "Lib/random.py"
    pyFns := ["main"]
    statement := "--choice picks from its list, and with no argument main returns the help text."
    source := "Doc/library/random.rst, command-line usage", status := .proven
    prop := ``MainChoices, thm := some ``mainChoices_proven },

  /- Exact results, over binary64 where floats are involved (DistFormula, ExactStream, SeedExact, SystemF64) -/
  { id := "rand-seed-reaches", pyFile := "Lib/random.py"
    pyFns := ["Random.seed"]
    statement := "seed(a, version) hands super().seed exactly: None, the int, an int subclass, a hashed float, the v1 string hash for str/bytes with version 1, int.from_bytes(b + sha512(b).digest()) for str (UTF-8)/bytes/bytearray with version 2, the hashed str/bytes or the unhashable bytearray for other versions, TypeError for other types; then the C state and gauss_next = None, or nothing changed on an exception."
    source := "Random.seed docstring; Lib/random.py:146-174", status := .proven
    prop := ``SeedReaches, thm := some ``seedReaches_proven },
  { id := "rand-dunder-state-round-trip", pyFile := "Lib/random.py"
    pyFns := ["Random.__getstate__", "Random.__setstate__"]
    statement := "__getstate__ is getstate, and __setstate__(__getstate__()) restores the object exactly, gauss_next included, whatever the target held."
    source := "Lib/random.py:213-217", status := .proven
    prop := ``DunderStateRoundTrip, thm := some ``dunderStateRoundTrip_proven },
  { id := "rand-randbelow-with-exact", pyFile := "Lib/random.py"
    pyFns := ["Random._randbelow_with_getrandbits"]
    statement := "_randbelow_with_getrandbits(n) returns the first value below n among the calls getrandbits(n.bit_length()), after exactly the calls up to it, and propagates the first exception."
    source := "Lib/random.py:245-252", status := .proven
    prop := ``RandbelowWithExact, thm := some ``randbelowWithExact_proven },
  { id := "rand-randbelow-without-exact", pyFile := "Lib/random.py"
    pyFns := ["Random._randbelow_without_getrandbits"]
    statement := "Over binary64: for 0 < n < 2**53 the result is floor(u * 2**53) % n for the first random() value u below (2**53 - 2**53 % n) / 2**53; for n >= 2**53 it first issues the UserWarning (raising it before any draw under an error filter), then floor(u * float(n)) after one draw."
    source := "Lib/random.py:254-272", status := .proven
    prop := ``RandbelowWithoutExact, thm := some ``randbelowWithoutExact_proven },
  { id := "rand-choice-exact", pyFile := "Lib/random.py"
    pyFns := ["Random.choice"]
    statement := "choice(seq) is seq[_randbelow(len(seq))]: IndexError before any draw when empty, else exactly one _randbelow(len(seq)) and that item, with every exception propagated."
    source := "Lib/random.py:347-354", status := .proven
    prop := ``ChoiceExact, thm := some ``choiceExact_proven },
  { id := "rand-shuffle-exact", pyFile := "Lib/random.py"
    pyFns := ["Random.shuffle"]
    statement := "shuffle performs exactly the Fisher-Yates steps: for i from len(x)-1 down to 1, one _randbelow(i+1) = j and the swap of x[i] and x[j]."
    source := "Lib/random.py:356-363", status := .proven
    prop := ``ShuffleExact, thm := some ``shuffleExact_proven },
  { id := "rand-sample-exact", pyFile := "Lib/random.py"
    pyFns := ["Random.sample"]
    statement := "sample picks the pool branch when n <= setsize; a pool step calls _randbelow(n - i), takes pool[j] and moves pool[n-i-1] to slot j; a set step redraws _randbelow(n) until the index is new and takes population[j]."
    source := "Lib/random.py:438-458", status := .proven
    prop := ``SampleExact, thm := some ``sampleExact_proven },
  { id := "rand-choices-exact", pyFile := "Lib/random.py"
    pyFns := ["Random.choices"]
    statement := "Over binary64: each unweighted item is population[floor(random() * (float(n) + 0.0))], each weighted item population[bisect(cum_weights, random() * total, 0, n - 1)], one draw per item; weights are accumulated, and total = cum_weights[-1] + 0.0 must be > 0 and finite."
    source := "Lib/random.py:466-495", status := .proven
    prop := ``ChoicesExact, thm := some ``choicesExact_proven },
  { id := "rand-uniform-f64", pyFile := "Lib/random.py"
    pyFns := ["Random.uniform"]
    statement := "Over binary64, uniform(a, b) is a + (b - a) * random() after one draw, and for finite a <= b with b - a finite and random() in [0, 1) it is >= a."
    source := "docstring, Lib/random.py:501-509", status := .proven
    prop := ``UniformF64, thm := some ``uniformF64_proven },
  { id := "rand-triangular-f64", pyFile := "Lib/random.py"
    pyFns := ["Random.triangular"]
    statement := "Over binary64, triangular after one draw u: c = 0.5 or (mode - low) / (high - low), low when high - low == 0, then the swap for u > c and low + (high - low) * sqrt(u * c)."
    source := "Lib/random.py:524-534", status := .proven
    prop := ``TriangularF64, thm := some ``triangularF64_proven },
  { id := "rand-normal-f64", pyFile := "Lib/random.py"
    pyFns := ["Random.normalvariate", "Random.lognormvariate"]
    statement := "Over binary64, each round of normalvariate draws u1, r2, takes z = NV_MAGICCONST * (u1 - 0.5) / (1 - r2) and accepts when z*z/4 <= -log(1 - r2); the result is mu + z * sigma, and lognormvariate is exp of it on the same draws."
    source := "Lib/random.py:548-555, :603", status := .proven
    prop := ``NormalvariateF64, thm := some ``normalvariateF64_proven },
  { id := "rand-gauss-f64", pyFile := "Lib/random.py"
    pyFns := ["Random.gauss"]
    statement := "Over binary64, gauss with an empty cache draws u1, u2, returns mu + cos(u1*TWOPI) * sqrt(-2 log(1 - u2)) * sigma and caches sin(u1*TWOPI) * sqrt(-2 log(1 - u2)); with a cached z it returns mu + z * sigma without a draw and empties the cache."
    source := "Lib/random.py:584-593", status := .proven
    prop := ``GaussF64, thm := some ``gaussF64_proven },
  { id := "rand-expovariate-f64", pyFile := "Lib/random.py"
    pyFns := ["Random.expovariate"]
    statement := "Over binary64, expovariate(lambd) is -log(1.0 - random()) / lambd after one draw, ZeroDivisionError for a zero lambd."
    source := "Lib/random.py:623", status := .proven
    prop := ``ExpovariateF64, thm := some ``expovariateF64_proven },
  { id := "rand-expovariate-nonneg", pyFile := "Lib/random.py"
    pyFns := ["Random.expovariate"]
    statement := "Over binary64, for lambd > 0 and random() in [0, 1), expovariate raises nothing and returns a value >= 0, given a C log that is finite and <= 0 on (0, 1]."
    source := "docstring, Lib/random.py:610-612", status := .proven
    prop := ``ExpovariateNonneg, thm := some ``expovariateNonneg_proven },
  { id := "rand-vonmises-f64", pyFile := "Lib/random.py"
    pyFns := ["Random.vonmisesvariate"]
    statement := "Over binary64, vonmisesvariate is TWOPI * random() for kappa <= 1e-6; otherwise each round draws u1, u2 and accepts z = cos(pi*u1) by u2 < 1 - d*d or u2 <= (1 - d) * exp(d), d = z / (r + z), and the result is (mu +- acos((q + z) / (1 + q*z))) % TWOPI by a third draw."
    source := "Lib/random.py:642-665", status := .proven
    prop := ``VonmisesF64, thm := some ``vonmisesF64_proven },
  { id := "rand-gamma-f64", pyFile := "Lib/random.py"
    pyFns := ["Random.gammavariate"]
    statement := "Over binary64, gammavariate raises before any draw for alpha <= 0 or beta <= 0, is -log(1 - random()) * beta for alpha == 1, and beta times Cheng's loop (alpha > 1, ainv = sqrt(2 alpha - 1)) or the GS loop (alpha < 1)."
    source := "Lib/random.py:687-734", status := .proven
    prop := ``GammaF64, thm := some ``gammaF64_proven },
  { id := "rand-gamma-loops-f64", pyFile := "Lib/random.py"
    pyFns := ["Random.gammavariate"]
    statement := "Over binary64, one round of Cheng's loop and of the GS loop: the draws, the candidate x and the acceptance tests of Lib/random.py:701-711 and :720-733."
    source := "Lib/random.py:701-733", status := .proven
    prop := ``GammaLoopsF64, thm := some ``gammaLoopsF64_proven },
  { id := "rand-beta-pareto-weibull-f64", pyFile := "Lib/random.py"
    pyFns := ["Random.betavariate", "Random.paretovariate", "Random.weibullvariate"]
    statement := "Over binary64, betavariate is y / (y + gammavariate(beta, 1)) with y = gammavariate(alpha, 1), or 0.0 for y == 0; paretovariate is (1 - random()) ** (-1 / alpha); weibullvariate is alpha * (-log(1 - random())) ** (1 / beta)."
    source := "Lib/random.py:763-784", status := .proven
    prop := ``BetaParetoWeibullF64, thm := some ``betaParetoWeibullF64_proven },
  { id := "rand-binomial-f64", pyFile := "Lib/random.py"
    pyFns := ["Random.binomialvariate"]
    statement := "Over binary64, for n >= 0 and 0 < p < 1: random() < p for n == 1, n - binomialvariate(n, 1 - p) for p > 0.5, the BG loop with c = log2(1 - p) for n*p < 10, else the BTRS loop with spq, b, a, c, vr as in the source."
    source := "Lib/random.py:824-857", status := .proven
    prop := ``BinomialF64, thm := some ``binomialF64_proven },
  { id := "rand-binomial-loops-f64", pyFile := "Lib/random.py"
    pyFns := ["Random.binomialvariate"]
    statement := "Over binary64, one round of the BG loop (retry on ValueError, return x once y > n) and of the BTRS loop (retry on ZeroDivisionError or k outside [0, n], quick accept, the cached setup and the lgamma test)."
    source := "Lib/random.py:840-890", status := .proven
    prop := ``BinomialLoopsF64, thm := some ``binomialLoopsF64_proven },
  { id := "rand-lognorm-nonneg", pyFile := "Lib/random.py"
    pyFns := ["Random.lognormvariate"]
    statement := "Over binary64, with a C exp that is never NaN or negative on a non-NaN argument: when normalvariate gives a non-NaN x, lognormvariate gives exp(x) >= 0 on the same draws, or OverflowError('math range error')."
    source := "docstring, Lib/random.py:596-603", status := .proven
    prop := ``LognormNonneg, thm := some ``lognormNonneg_proven },
  { id := "rand-pareto-ge-one", pyFile := "Lib/random.py"
    pyFns := ["Random.paretovariate"]
    statement := "Over binary64, with a C pow that is +inf or >= 1 for 0 < x < 1, y < 0: for every alpha > 0 (inf included) and random() in [0, 1), paretovariate returns a value >= 1.0 or raises the OverflowError of **, after one draw."
    source := "Pareto distribution support [1, inf), Lib/random.py:768-773", status := .proven
    prop := ``ParetoGeOne, thm := some ``paretoGeOne_proven },
  { id := "rand-weibull-nonneg", pyFile := "Lib/random.py"
    pyFns := ["Random.weibullvariate"]
    statement := "Over binary64, with a C log <= 0 on (0, 1] and a C pow >= +0 for positive arguments: for finite alpha > 0, beta > 0 (inf included) and random() in [0, 1), weibullvariate returns a value >= 0.0 or raises the OverflowError of **, after one draw."
    source := "Weibull distribution support [0, inf), Lib/random.py:775-784", status := .proven
    prop := ``WeibullNonneg, thm := some ``weibullNonneg_proven },
  { id := "rand-beta-exits", pyFile := "Lib/random.py"
    pyFns := ["Random.betavariate"]
    statement := "Over binary64, with any C library where exp(NaN) is NaN, every betavariate call raises or returns for some sequence of draws."
    source := "invariant: no hang", status := .refuted
    prop := ``BetaExitsForSomeDraws, thm := some ``betaExitsForSomeDraws_refuted
    bug := some "corelibs-random-nan-parameters"
    notes := "alpha = nan hangs in the first gammavariate; beta = nan in the second (betavariate_nan_beta_f64)." },
  { id := "rand-sysrandom-random-exact", pyFile := "Lib/random.py"
    pyFns := ["SystemRandom.random"]
    statement := "SystemRandom.random() reads exactly os.urandom(7) and returns the exact (int.from_bytes(b) >> 3) / 2**53, with numerator below 2**53; an os.urandom failure propagates."
    source := "docstring, Lib/random.py:906-908", status := .proven
    prop := ``SysRandomExact, thm := some ``sysRandomExact_proven },
  { id := "rand-sysrandom-getrandbits-exact", pyFile := "Lib/random.py"
    pyFns := ["SystemRandom.getrandbits"]
    statement := "SystemRandom.getrandbits(k): negative int or float k raises ValueError before any read; int k >= 0 reads (k+7)//8 bytes and returns int.from_bytes(b) >> (numbytes*8 - k) < 2**k; a float k >= 0 or NaN raises TypeError."
    source := "docstring, Lib/random.py:910-916", status := .proven
    prop := ``SysGetrandbitsExact, thm := some ``sysGetrandbitsExact_proven },
  { id := "rand-sysrandom-randbytes-exact", pyFile := "Lib/random.py"
    pyFns := ["SystemRandom.randbytes"]
    statement := "SystemRandom.randbytes(n) is os.urandom(n): the bytes it returns for 0 <= n <= sys.maxsize, ValueError for negative n, OverflowError past Py_ssize_t, TypeError for a non-integer."
    source := "comment, Lib/random.py:920-921", status := .proven
    prop := ``SysRandbytesExact, thm := some ``sysRandbytesExact_proven },
  { id := "rand-init-subclass-chains", pyFile := "Lib/random.py"
    pyFns := ["Random.__init_subclass__"]
    statement := "Random.__init_subclass__ passes control and the class keywords on: class creation runs the same later hooks, and the same TypeError for stray keywords, as without it."
    source := "Doc/reference/datamodel.rst, Customizing class creation", status := .refuted
    prop := ``InitSubclassChains, thm := some ``initSubclassChains_refuted
    bug := some "corelibs-random-init-subclass-super"
    notes := "No super().__init_subclass__(**kwargs): a mixin hook after Random never runs, and class keywords are swallowed." },
  { id := "rand-init-subclass-stops", pyFile := "Lib/random.py"
    pyFns := ["Random.__init_subclass__"]
    statement := "The hooks before Random's in the MRO run, Random's assigns _randbelow by the MRO loop, and nothing after it runs, whatever the keywords."
    source := "Lib/random.py:225-243", status := .proven
    prop := ``InitSubclassStops, thm := some ``initSubclassStops_proven },
  { id := "rand-main-test", pyFile := "Lib/random.py"
    pyFns := ["main"]
    statement := "main --test N raises StatisticsError for N < 2: before any draw for N <= 0, after one random() for N = 1; for N >= 2 it runs the rest of _test and returns ''."
    source := "Lib/random.py:1060-1062, :971-988", status := .proven
    prop := ``MainTest, thm := some ``mainTest_proven },

  /- Float values still open, over binary64 -/
  { id := "rand-randbelow-without-huge", pyFile := "Lib/random.py"
    pyFns := ["Random._randbelow_without_getrandbits"]
    statement := "For n >= 2**53, floor(random() * n) is below n."
    source := "docstring, Lib/random.py:255", status := .open, prop := ``RandbelowWithoutHuge
    notes := "Needs a bound on the rounding of random() * float(n) near n." },
  { id := "rand-choices-index-in-range", pyFile := "Lib/random.py"
    pyFns := ["Random.choices"]
    statement := "choices on a non-empty population never raises IndexError: floor(random() * n) < n and the bisect result is at most n - 1."
    source := "Doc/library/random.rst choices", status := .open, prop := ``ChoicesIndexInRange
    notes := "Needs a bound on the rounding of random() * n near n. The exact part is rand-choices-exact." },
  { id := "rand-uniform-range", pyFile := "Lib/random.py"
    pyFns := ["Random.uniform"]
    statement := "uniform(a, b) lies between a and b, up to rounding, for finite a and b whose difference does not overflow."
    source := "docstring, Lib/random.py:501", status := .open, prop := ``UniformInRange
    notes := "The lower half is proven in rand-uniform-f64; the upper half needs fl(a + fl(fl(b - a) * u)) <= b. python/cpython#134668 records the overflow case as not worth changing." },
  { id := "rand-binomial-range", pyFile := "Lib/random.py"
    pyFns := ["Random.binomialvariate"]
    statement := "binomialvariate(n, p) lies in [0, n] for valid arguments."
    source := "docstring, Lib/random.py:797-799", status := .open, prop := ``BinomialInRange
    notes := "The BTRS branch rejects k outside [0, n], but the BG branch needs the float reasoning on its loop." },
  { id := "rand-parse-args", pyFile := "Lib/random.py", pyFns := ["_parse_args"]
    statement := "_parse_args(arg_list), whole body, for every world and list of arguments: ArgumentParser() is made, sys.argv[1:] is read for None, then parse_args of the parser with -h, the exclusive -c/--choice (one or more), -i/--integer, -f/--float, the hidden --test (10000 without a value) and input (any number): -h prints the help and is SystemExit(0), an error prints its exact message and is SystemExit(2), a success gives the namespace, and only then format_help() runs. An accepted command line has choice None or a list, integer, float and test None or a converted text (test also 10000), input a list, and at most one of the first four is not None; without options every argument is in input."
    source := "Lib/random.py:1020-1044; Lib/argparse.py:2148-2504, :2536-2958", status := .proven
    prop := ``Cli.ParseArgsLaw, thm := some ``Cli.parseArgsLaw_proven
    notes := "argparse is the mirror of CoreLibs/Cli/Argparse.lean for this parser (abbreviations, -xyz chains, '=' arguments, --, negative numbers, mutual exclusion, conversions and their messages); int(), float(), \\d, difflib's suggestion and the layout of usage and help stay parameters. No other function satisfies the first statement. Difftest difftest/climain_diff.py replays recorded runs in which any operation may raise. Limits: import argparse does not fail, gettext gives the English messages, arg_list is None or a list of exact str. The data of the parser is compared with the real one (rand.parser)." },
  { id := "rand-main-cli", pyFile := "Lib/random.py", pyFns := ["main"]
    statement := "main(arg_list), whole body from the command line to the result, for every list of arguments (sys.argv[1:] for None) and every world: the arguments go through the parser of _parse_args (-h: help and SystemExit(0); an error: its message and SystemExit(2)), format_help() runs, and then the first that is given decides. -c with a list: choice(list). -i N, 0 and negative too: randint(1, N). -f X, 0.0 too: uniform(0, X). --test N with N not 0 (10000 without a value): _test(N), and '' is returned. Otherwise, and for --test 0, the arguments without an option: none gives the help text, two or more choice(them), and one: if int() takes it, randint(1, N), whose ValueError (N < 1) leads to uniform(0, float(N)), or to the OverflowError of float(N); if only float() takes it, uniform(0, X); if neither does, choice(its words by split()). A ValueError of uniform for the one argument becomes AttributeError(\"'float' object has no attribute 'split'\"). Every other exception of a call is passed on, and a value is returned as it is. No other function meets this."
    source := "Lib/random.py:1047-1083, :1020-1044; Doc/library/random.rst, command-line usage", status := .proven
    prop := ``Cli.MainLaw, thm := some ``Cli.mainLaw_proven
    notes := "choice, randint, uniform, _test, int() and float() of a text, float() of an int and split() are operations of the world, any functions; what the first three do is in their own entries. Limits: those of rand-parse-args. Wrong functions refuted: intOne_wrong (-i N gives 1), noFloat_wrong (-f not looked at), intTruth_wrong (-i 0 as not given), oneIsChoice_wrong, noFallback_wrong, testHelp_wrong, splitAfter_wrong. Test: difftest/mend3_randmain_diff.py, the real main with scripted functions and with the real ones." },
  { id := "rand-parse-args-wrong", pyFile := "Lib/random.py", pyFns := ["_parse_args"]
    statement := "Not _parse_args: no mutual exclusion for -f, --test without a value 1000, -i read by float(), input of one argument, -c of one argument, another formatter, the help made first, sys.argv used for an empty list too."
    source := "Lib/random.py:1020-1044", status := .proven
    prop := ``Cli.ParseArgsWrong, thm := some ``Cli.parseArgsWrong_proven
    notes := "Each is refuted on one command line." },
  { id := "rand-sample-threshold", pyFile := "Lib/random.py"
    pyFns := ["Random.sample"]
    statement := "Random.sample from the check of k on: ValueError before any draw for k < 0 or k > n; for k <= 5 the pool loop exactly when n <= 21; for k > 5 the pool loop exactly when n <= 21 + 4**m, m the least with 4**m >= 3k; the set loop else."
    source := "Lib/random.py:434-458", status := .proven
    prop := ``Mend.Sample, thm := some ``Mend.sample_proven
    notes := "CoreLibs/Rand/Mend.lean, beside rand-sample-exact (the loops and the counts). Wrong functions refuted there by the arguments that randbelow gets: 21 for every k, 20, the floor of the logarithm, always the pool. Limit: ceil(log(3k, 4)) is taken as exact, which the difftest checks up to k = 2**40." }
]

end PyLean.CoreLibs.Rand
