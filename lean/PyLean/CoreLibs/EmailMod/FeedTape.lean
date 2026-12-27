import PyLean.CoreLibs.EmailMod.Tape
import PyLean.CoreLibs.EmailMod.Feed

/-! The functions of feedparser.py by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh

def feedIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "BufferedSubFile.__init__" => unit (subInit W (x.v 0))
  | "BufferedSubFile.push_eof_matcher" => unit (pushMatcher W (x.v 0, x.v 1))
  | "BufferedSubFile.pop_eof_matcher" => popMatcher W (x.v 0)
  | "BufferedSubFile.close" => unit (subClose W (x.v 0))
  | "BufferedSubFile.readline" => subReadline W fuel (x.v 0)
  | "BufferedSubFile.unreadline" => unit (unreadline W (x.v 0, x.v 1))
  | "BufferedSubFile.push" => unit (subPush W (x.v 0, x.v 1))
  | "BufferedSubFile.pushlines" => unit (pushLines W (x.v 0, x.v 1))
  | "BufferedSubFile.__iter__" => subIter W (x.v 0)
  | "BufferedSubFile.__next__" => subNext W (x.v 0)
  | "FeedParser.__init__" => unit (feedInit W (x.v 0, x.o 1, x.o 2))
  | "FeedParser._set_headersonly" => unit (setHeadersonly W (x.v 0))
  | "FeedParser.feed" => unit (feed W (x.v 0, x.v 1))
  | "FeedParser._call_parse" => unit (callParse W (x.v 0))
  | "FeedParser.close" => feedClose W (x.v 0)
  | "FeedParser._new_message" => unit (newMessage W (x.v 0))
  | "FeedParser._pop_message" => popMessage W (x.v 0)
  | "FeedParser._parsegen" => unit (parsegen W fuel (x.v 0))
  | "FeedParser._parse_headers" => unit (parseHeaders W (x.v 0, elems (x.v 1)))
  | "BytesFeedParser.feed" => unit (bytesFeed W (x.v 0, x.v 1))
  | _ => none
end PyLean.CoreLibs.EmailMod
