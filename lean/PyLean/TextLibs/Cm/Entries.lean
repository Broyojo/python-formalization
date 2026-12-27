import PyLean.Registry
import PyLean.TextLibs.Cm.Wrong

/-! Registry entries of Lib/cmd.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.Registry PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
namespace Cm
def Loop : Prop := ∀ (U O : Type) (W : World U O), (Only (InitSteps W) fun a => init W a.1 a.2.1 a.2.2) ∧ ∀ n, Only (CmdloopSteps W n) (cmdloop W n)
theorem loop_proven : Loop := fun _ _ W => ⟨init_only W, cmdloop_only W⟩
def Hooks : Prop := ∀ U O : Type, HookSteps (U := U) (O := O)
theorem hooks_proven : Hooks := fun _ _ => hooks_only
def Lines : Prop := ∀ (U O : Type) (W : World U O), W.isNone W.none = true → Only (ParseSteps W) (parseline W) ∧ Only (OnecmdSteps W) (onecmd W) ∧ (Only (EmptySteps W) fun _ => emptyline W) ∧ Only (DefaultSteps W) (default_ W)
theorem lines_proven : Lines := fun _ _ W h => ⟨parseline_only W, onecmd_only W h, emptyline_only W, default_only W⟩
def Completes : Prop := ∀ (U O : Type) (W : World U O), Only (CnamesSteps W) (completenames W) ∧ (Only (CompleteSteps W) fun a => complete W a.1 a.2) ∧ (Only (NamesSteps W) fun _ => getNames W) ∧ Only (ChelpSteps W) fun a => completeHelp W a.1 a.2
theorem completes_proven : Completes := fun _ _ W => ⟨completenames_only W, complete_only W, getNames_only W, completeHelp_only W⟩
def Help : Prop := ∀ (U O : Type) (W : World U O), Only (HelpSteps W) (doHelp W) ∧ Only (TopicsSteps W) fun a => printTopics W a.1 a.2.1 a.2.2
theorem help_proven : Help := fun _ _ W => ⟨doHelp_only W, printTopics_only W⟩
def Columns : Prop := (∀ (U O : Type) (W : World U O), Only (ColumnSteps W) fun a => columnize W a.1 a.2) ∧ WidthLaw
theorem columns_proven : Columns := ⟨fun _ _ W => columnize_only W, width_law⟩
end Cm

def cmScope : String := "TextLibs/Cm/Body.lean mirrors the file. What a method calls on self can be overridden, so every such call is a step, as is every attribute that is read or set, readline, input, the files, __doc__ and cleandoc: each gives any value of its type or any exception and may change everything outside. Lines and names are texts, as are the attributes prompt, ruler, lastcmd, completekey and the headers; identchars does not change during a call of parseline. Each statement has every step in its order and holds for only one function; the wrong functions are refuted in Cm/Wrong.lean. Difftest: difftest/textlibs_cmd.py. "

def cmEntries : List Entry := [
  { id := "cm-loop", pyFile := "Lib/cmd.py", pyFns := ["Cmd.__init__", "Cmd.cmdloop"]
    statement := "__init__ stores stdin and stdout, those of sys for None, an empty cmdqueue and completekey. cmdloop calls preloop; with use_rawinput and a completekey it imports readline, keeps the old completer, sets self.complete and binds the key in the words of the backend, and any ImportError of that is nothing. Then it stores intro if it is not None, writes the attribute intro if it is true, and takes line after line: the first of cmdqueue, else input(prompt) with 'EOF' for EOFError, else, without use_rawinput, a line of stdin without \\r and \\n at its end after the prompt is written and flushed, 'EOF' for an empty one; each goes through precmd, onecmd and postcmd, up to the first true value of postcmd; then postloop. After that, and after any exception of it, use_rawinput and completekey are read again, and with both the old completer is set, where an ImportError is nothing and another exception is the outcome."
    source := "Lib/cmd.py:79-158", status := .proven
    prop := ``Cm.Loop, thm := some ``Cm.loop_proven
    notes := cmScope ++ "The loop has a bound n; more lines are modelFuel. The test of cmdqueue and its pop(0) are one step. Wrong functions: init_wrong, cmdloop_wrong." },
  { id := "cm-hooks", pyFile := "Lib/cmd.py", pyFns := ["Cmd.precmd", "Cmd.postcmd", "Cmd.preloop", "Cmd.postloop", "Cmd.completedefault"]
    statement := "precmd gives the line and postcmd gives stop, the same objects, whatever the other argument is; preloop and postloop give None; completedefault gives an empty list for any arguments. None of them changes anything or raises."
    source := "Lib/cmd.py:161-181, 248-255", status := .proven
    prop := ``Cm.Hooks, thm := some ``Cm.hooks_proven
    notes := cmScope ++ "The bodies are constant. Wrong functions: hooks_wrong, one for each." },
  { id := "cm-lines", pyFile := "Lib/cmd.py", pyFns := ["Cmd.parseline", "Cmd.onecmd", "Cmd.emptyline", "Cmd.default"]
    statement := "parseline takes the blanks around the line away; an empty line gives (None, None, ''); a first '?' becomes 'help ', a first '!' 'shell ' if there is do_shell, else (None, None, line). The command is the longest start of identchars, the argument the rest without blanks around it, and the third the line as it is then. onecmd asks parseline: an empty line goes to emptyline, no command to default; else the line is stored in lastcmd, and '' after that for 'EOF'; an empty command goes to default, as does one for which do_<command> is missing (AttributeError) or None; else that is called with the argument. emptyline gives onecmd(lastcmd), or None if that is empty. default writes '*** Unknown syntax: ', the line and a line end."
    source := "Lib/cmd.py:183-246", status := .proven
    prop := ``Cm.Lines, thm := some ``Cm.lines_proven
    notes := cmScope ++ "The one hypothesis says that None is None. Wrong functions: parseline_wrong, onecmd_wrong, emptyline_wrong, default_wrong." },
  { id := "cm-complete", pyFile := "Lib/cmd.py", pyFns := ["Cmd.completenames", "Cmd.complete", "Cmd.get_names", "Cmd.complete_help"]
    statement := "completenames gives, in the order of get_names and with repetitions, what is behind do_ of the names that start with do_<text>. complete, for the state 0, takes the buffer of readline without blanks at its start and moves both positions by their number; if the word starts at 0 or before, completenames is the function, else parseline of the line gives the command, and the function is complete_<command>, or completedefault without a command or that attribute; its value for (text, line, begidx, endidx) is stored. For every state it gives the item of that number of what is stored, None for IndexError. get_names is dir of the class. complete_help gives the texts of completenames and the names behind help_ that start with the first argument, each once."
    source := "Lib/cmd.py:257-300", status := .proven
    prop := ``Cm.Completes, thm := some ``Cm.completes_proven
    notes := cmScope ++ "complete_help gives a list of a set, whose order is not modelled: the model gives it sorted, and the difftest compares it so. It is for at least one argument. Wrong functions: completenames_wrong, complete_wrong, getNames_wrong, completeHelp_wrong." },
  { id := "cm-help", pyFile := "Lib/cmd.py", pyFns := ["Cmd.do_help", "Cmd.print_topics"]
    statement := "do_help with an argument calls help_<arg> if that attribute is there. If not (AttributeError), it writes the docstring of do_<arg>, cleaned, if that is not empty; if it is empty, or any step up to the end of that writing raises AttributeError, it writes nohelp % (arg,). Without an argument the commands are the names behind do_, sorted, each once; one with a name help_<command> has help, else its docstring decides; the misc topics are the names behind help_ that are no command, sorted. It writes doc_leader and calls print_topics for the commands with help, the misc topics and the commands without, each with its header, 15 and 80. print_topics does nothing without items; else it writes the header, the ruler once for each character of that if it is not empty, calls columnize with maxcol - 1, and writes an empty line; cmdlen is not looked at."
    source := "Lib/cmd.py:302-357", status := .proven
    prop := ``Cm.Help, thm := some ``Cm.help_proven
    notes := cmScope ++ "Sorting is by code points. That the removal of a topic from the set while the loop runs does not matter for later commands is part of the proof (loop_walk). Wrong functions: doHelp_wrong, printTopics_wrong." },
  { id := "cm-columnize", pyFile := "Lib/cmd.py", pyFns := ["Cmd.columnize"]
    statement := "'<empty>' for no items; TypeError 'list[i] not a string for i in ' with the numbers of all items that are no texts; one item as it is. Two or more go down the columns, in the smallest number of rows, less than the number of items, for which the longest items of all columns with two spaces between fit in displaywidth; a line has its items without empty ones at its end, each filled up with spaces to the width of its column; if no number of rows fits, each item is a line. So no line is longer than displaywidth but one that is an item alone."
    source := "Lib/cmd.py:359-414", status := .proven
    prop := ``Cm.Columns, thm := some ``Cm.columns_proven
    notes := cmScope ++ "displaywidth is an int, also a negative one. Length is the number of characters, as in the source. Wrong functions: columnize_wrong." }
]
end PyLean.TextLibs
