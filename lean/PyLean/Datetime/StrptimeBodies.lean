import PyLean.Datetime.StrptimeSpec
import PyLean.Datetime.StrptimeCoreSpec

/-! The statements of `StrptimeSpec.lean`, `StrptimePatSpec.lean` and `StrptimeCoreSpec.lean` for the mirrors, as the registry
names them. -/

namespace PyLean.Datetime

def SeqToREBody : Prop := SeqToREIs (fun xs d alt => seqToRE xs d alt)
theorem seqToREBody_proven : SeqToREBody := seqToRE_is
def JulianBody : Prop := JulianIs calcJulianFromUorW
theorem julianBody_proven : JulianBody := calcJulian_is
def ParseTzBody : Prop := ParseTzIs parseTz
theorem parseTzBody_proven : ParseTzBody := parseTz_is
def PatternBody : Prop := PatternIs patternE
theorem patternBody_proven : PatternBody := pattern_is
def TimeREInitBody : Prop := InitIs timeREInit
theorem timeREInitBody_proven : TimeREInitBody := init_is
def CompileBody : Prop := CompileIs compileE
theorem compileBody_proven : CompileBody := compile_is
def StrptimeCoreBody : Prop := CoreIs strptimeCore
theorem strptimeCoreBody_proven : StrptimeCoreBody := core_is
def StrptimeBody : Prop := StrptimeIs strptimeE
theorem strptimeBody_proven : StrptimeBody := strptime_is

end PyLean.Datetime
