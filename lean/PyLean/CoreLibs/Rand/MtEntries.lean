import PyLean.Registry
import PyLean.CoreLibs.Rand.MtWrong

/-! Registry entries of `MtWords.lean` and `MtObjects.lean`: the functions of `Modules/_randommodule.c` in full. For each of
them `MtWrong.lean` proves that only the mirror satisfies the statement, and refutes wrong functions. -/

namespace PyLean.CoreLibs.Rand

open PyLean.Registry

def mtEntries : List Entry := [
  { id := "rand-genrand-word", pyFile := "Modules/_randommodule.c", pyFns := ["genrand_uint32"]
    statement := "From any valid state, genrand_uint32 returns the tempered word of the slot index, and index goes up by one. With index < 624 no word changes. With index = 624 all 624 words are first replaced by the next 624 of the MT19937 recurrence x[k+624] = x[k+397] ^ (upper(x[k]) | lower(x[k+1]))A, the word returned is that of slot 0, and index is 1."
    source := "Matsumoto and Nishimura's definition, as cited at _randommodule.c:3-5; _randommodule.c:135-166", status := .proven
    prop := ``GenrandWord, thm := some ``genrandWord_proven },
  { id := "rand-init-by-array-words", pyFile := "Modules/_randommodule.c", pyFns := ["init_by_array"]
    statement := "For a key with at least one word, init_by_array leaves index = 624, word 0 = 0x80000000 and in the slots 1 to 623 the words of one sequence: 624 words of init_genrand(19650218); max(624, len(key)) rounds that mix in the words of the key, cyclically, plus their positions; and 623 rounds that take away the slot's number. Nothing of the old state is left."
    source := "Matsumoto and Nishimura's init_by_array, _randommodule.c:220-244", status := .proven
    prop := ``InitByArrayWords, thm := some ``initByArrayWords_proven },
  { id := "rand-random-double", pyFile := "Modules/_randommodule.c", pyFns := ["_random_Random_random_impl"]
    statement := "random() draws two words w1 and w2, in that order, and returns the double m / 2**53 with m = (w1 >> 5) * 2**26 + (w2 >> 6) < 2**53: exactly that number, no operation of the C expression rounds, and +0.0 for m = 0. The state is the one after the two words."
    source := "_randommodule.c:168-193; random() docstring", status := .proven
    prop := ``RandomDouble, thm := some ``randomDouble_proven },
  { id := "rand-getrandbits-bits", pyFile := "Modules/_randommodule.c", pyFns := ["_random_Random_getrandbits_impl"]
    statement := "For k < 2**64: k = 0 gives 0 and draws nothing. k <= 32 gives the k high bits of the next word. For k > 32 no memory for the words is a MemoryError with nothing drawn; otherwise (k-1)//32 whole words are drawn, the first the lowest, and then one more, whose high bits are the remaining high bits of the result. The state is the one after these words."
    source := "getrandbits docstring; _randommodule.c:507-550", status := .proven
    prop := ``GetrandbitsBits, thm := some ``getrandbitsBits_proven },
  { id := "rand-getrandbits-any", pyFile := "Modules/_randommodule.c", pyFns := ["_random_Random_getrandbits_impl"]
    statement := "getrandbits(k) for any object k: k is converted by its __index__, whose exception is the outcome (a TypeError without one); then a negative int is ValueError 'Cannot convert negative int' and one of 2**64 or more is OverflowError 'Python int too large for C uint64_t', nothing drawn; otherwise the bits are drawn from the generator as __index__ left it."
    source := "Objects/longobject.c:1812-1830, 1282-1463; clinic/_randommodule.c.h", status := .proven
    prop := ``GetrandbitsBody, thm := some ``getrandbitsBody_proven },
  { id := "rand-seed-time-pid-key", pyFile := "Modules/_randommodule.c", pyFns := ["random_seed_time_pid"]
    statement := "random_seed_time_pid reads the wall clock, the process id and the monotonic clock, in that order, and seeds with the five words: low and high word of the time, the pid, low and high word of the monotonic clock. An exception of a clock is the outcome, with the generator unchanged and the later clock not read."
    source := "_randommodule.c:264-291", status := .proven
    prop := ``SeedTimePidBody, thm := some ``seedTimePidBody_proven
    notes := "The clocks and the pid are inputs of the model. The difftest covers the key and the state it gives, not failing clocks." },
  { id := "rand-seed-any", pyFile := "Modules/_randommodule.c", pyFns := ["random_seed"]
    statement := "random_seed with no argument or None seeds with the system's entropy, and when that raises, whatever it raises, by random_seed_time_pid. With an int, of a subclass too, the key is the 32-bit words of its absolute value, the lowest first, as many as its bits need and one for 0. With any other object it is the words of its hash modulo 2**64, and an exception of __hash__ is the outcome, in the state that __hash__ left. No memory for the key is a MemoryError with the generator unchanged."
    source := "seed() docstring; _randommodule.c:294-379", status := .proven
    prop := ``SeedBody, thm := some ``seedBody_proven
    notes := "int objects are always allocated. The difftest seeds with ints and scripted objects, not with None." },
  { id := "rand-seed-method-any", pyFile := "Modules/_randommodule.c", pyFns := ["_random_Random_seed_impl"]
    statement := "seed() is random_seed(None) and seed(n) is random_seed(n), exceptions and the state after them included. More arguments are TypeError 'seed expected at most 1 argument, got N' with nothing changed."
    source := "seed() docstring; clinic/_randommodule.c.h:48-68, _randommodule.c:396-403", status := .proven
    prop := ``SeedMethodBody, thm := some ``seedMethodBody_proven },
  { id := "rand-init-any", pyFile := "Modules/_randommodule.c", pyFns := ["random_init_impl"]
    statement := "_random.Random.__init__ on an instance, new or in use: keyword arguments are TypeError 'Random() takes no keyword arguments', unless the class has its own __new__, which makes them pass; then more than one argument is TypeError 'Random expected at most 1 argument, got N'; both leave the generator unchanged. Otherwise the outcome and the state are those of random_seed with the argument, or with none."
    source := "clinic/_randommodule.c.h:150-176, _randommodule.c:562-566", status := .proven
    prop := ``InitBody, thm := some ``initBody_proven },
  { id := "rand-setstate-any", pyFile := "Modules/_randommodule.c", pyFns := ["_random_Random_setstate_impl"]
    statement := "setstate refuses what is no tuple (TypeError) and a length other than 625 (ValueError). Then the first of the 624 words that is no int in [0, 2**64) is the outcome: TypeError 'an integer is required', its __index__ not called, or an OverflowError. Then the index is converted, by __index__ if it has one, whose exception is the outcome; beyond a C long it is an OverflowError, outside [0, 624] ValueError 'invalid state'. No failure writes to the generator. Otherwise its state is the words modulo 2**32 and that index."
    source := "setstate() docstring; _randommodule.c:455-493, Objects/longobject.c:673-684, 757-804", status := .proven
    prop := ``SetstateBody, thm := some ``setstateBody_proven }
]

end PyLean.CoreLibs.Rand
