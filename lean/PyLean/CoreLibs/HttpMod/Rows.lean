import PyLean.CoreLibs.HttpMod.RespWrong
import PyLean.CoreLibs.HttpMod.ConnWrong
import PyLean.CoreLibs.HttpMod.TextRows
import PyLean.CoreLibs.HttpMod.Example

/-! What the registry names: for each function its exact statement, and that wrong functions do not have it. `type_of%` stands for the statement of the theorem after it. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli

def ReadHeadersRow : Prop :=
  (∀ (ω U σ : Type) (_ : HasExt σ ω) (W : World ω U), ValH (HeadersIs (σ := σ) W) (fun i => readHeaders W i.1 i.2)) ∧
  (type_of% headersWrong)
theorem readHeadersRow_proven : ReadHeadersRow := ⟨fun _ _ _ _ W => headersE W, headersWrong⟩
def ParseHeadersRow : Prop :=
  (∀ (ω U σ : Type) (_ : HasExt σ ω) (W : World ω U), ValH (ParseLinesIs (σ := σ) W) (fun l => parseLines W l)) ∧
  (∀ (ω U σ : Type) (_ : HasExt σ ω) (W : World ω U), ValH (ParseIs (σ := σ) W) (fun i => parseHeaders W i.1 i.2)) ∧
  (type_of% parseLinesWrong) ∧ (type_of% parseWrong)
theorem parseHeadersRow_proven : ParseHeadersRow := ⟨fun _ _ _ _ W => parseLinesE W, fun _ _ _ _ W => parseE W, parseLinesWrong, parseWrong⟩
def ResponseInitRow : Prop :=
  (∀ (ω U σ : Type) (_ : HasExt σ ω) (W : World ω U), ValH (InitRIs (σ := σ) W) (initR W)) ∧
  (type_of% initWrong)
theorem responseInitRow_proven : ResponseInitRow := ⟨fun _ _ _ _ W => initE W, initWrong⟩
def ReadStatusRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (fun (_ : Unit) => StatusIs W) (fun _ => readStatus W)) ∧
  (type_of% statusWrong)
theorem readStatusRow_proven : ReadStatusRow := ⟨fun _ _ W => statusE W, statusWrong⟩
def CheckCloseRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (CheckCloseIs W) (checkClose W)) ∧
  (type_of% checkWrong)
theorem checkCloseRow_proven : CheckCloseRow := ⟨fun _ _ W => checkE W, checkWrong⟩
def BeginRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (U1 (BeginIs W)) (begin W)) ∧
  (type_of% beginWrong)
theorem beginRow_proven : BeginRow := ⟨fun _ _ W => beginE W, beginWrong⟩
def CloseFileRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (U1 fun (_ : Unit) => CloseConnIs W) (fun _ => closeConn W)) ∧
  (∀ (ω U : Type) (W : World ω U), ValH (U1 fun (_ : Unit) => FlushIs W) (fun _ => flushR W)) ∧
  (∀ (ω U : Type) (W : World ω U), ValH (U1 fun (_ : Unit) => CloseIs W) (fun _ => closeR W)) ∧
  (type_of% closeConnWrong) ∧ (type_of% flushWrong) ∧ (type_of% closeWrong)
theorem closeFileRow_proven : CloseFileRow := ⟨fun _ _ W => closeConnE W, fun _ _ W => flushE W, fun _ _ W => closeE W, closeConnWrong, flushWrong, closeWrong⟩
def SafeReadRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (SafeIs W) (safeRead W)) ∧
  (∀ (ω U : Type) (W : World ω U), ValH (fun i : Nat × Nat => SafeIntoIs W i.1 i.2) (fun i => safeInto W i.1 i.2)) ∧
  (type_of% safeWrong) ∧ (type_of% safeIntoWrong)
theorem safeReadRow_proven : SafeReadRow := ⟨fun _ _ W => safeE W, fun _ _ W => safeIntoE W, safeWrong, safeIntoWrong⟩
def ChunkSizeRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (fun (_ : Unit) => SizeIs W) (fun _ => chunkSize W)) ∧
  (∀ (ω U : Type) (W : World ω U), ValH (U1 fun (_ : Unit) => TrailerIs W) (fun _ => trailer W)) ∧
  (∀ (ω U : Type) (W : World ω U), ValH (fun (_ : Unit) => LeftIs W) (fun _ => getChunkLeft W)) ∧
  (type_of% sizeWrong) ∧ (type_of% trailerWrong) ∧ (type_of% leftWrong)
theorem chunkSizeRow_proven : ChunkSizeRow := ⟨fun _ _ W => sizeE W, fun _ _ W => trailerE W, fun _ _ W => leftE W, sizeWrong, trailerWrong, leftWrong⟩
def ReadChunkedRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (ReadChunkedIs W) (readChunked W)) ∧
  (∀ (ω U : Type) (W : World ω U), ValH (fun (_ : Unit) => IntoChunkedIs W) (fun _ => intoChunked W)) ∧
  (type_of% readChunkedWrong) ∧ (type_of% intoChunkedWrong)
theorem readChunkedRow_proven : ReadChunkedRow := ⟨fun _ _ W => readChunkedE W, fun _ _ W => intoChunkedE W, readChunkedWrong, intoChunkedWrong⟩
def ReadRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (ReadIs W) (readR W)) ∧
  (type_of% readWrong)
theorem readRow_proven : ReadRow := ⟨fun _ _ W => readE W, readWrong⟩
def ReadintoRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (fun (_ : Unit) => ReadintoIs W) (fun _ => readinto W)) ∧
  (type_of% readintoWrong)
theorem readintoRow_proven : ReadintoRow := ⟨fun _ _ W => readintoE W, readintoWrong⟩
def Read1Row : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (Read1Is W) (read1R W)) ∧
  (∀ (ω U : Type) (W : World ω U), ValH (Read1ChunkedIs W) (read1Chunked W)) ∧
  (type_of% read1Wrong) ∧ (type_of% read1ChunkedWrong)
theorem read1Row_proven : Read1Row := ⟨fun _ _ W => read1E W, fun _ _ W => read1ChunkedE W, read1Wrong, read1ChunkedWrong⟩
def PeekRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (PeekIs W) (peekR W)) ∧
  (∀ (ω U : Type) (W : World ω U), ValH (fun (_ : Unit) => PeekChunkedIs W) (fun _ => peekChunked W)) ∧
  (type_of% peekWrong) ∧ (type_of% peekChunkedWrong)
theorem peekRow_proven : PeekRow := ⟨fun _ _ W => peekE W, fun _ _ W => peekChunkedE W, peekWrong, peekChunkedWrong⟩
def ReadlineRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (ReadlineIs W) (readlineR W)) ∧
  (type_of% readlineWrong)
theorem readlineRow_proven : ReadlineRow := ⟨fun _ _ W => readlineE W, readlineWrong⟩
def FilenoGetheaderRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (FilenoIs W) (fun _ => filenoR W)) ∧
  (∀ (ω U : Type) (W : World ω U), ValH (GetheaderIs W) (fun i => getheader W i.1 i.2)) ∧
  (∀ (ω U : Type) (W : World ω U), ValH (GetheadersIs W) (fun _ => getheaders W)) ∧
  (type_of% filenoWrong) ∧ (type_of% getheaderWrong) ∧ (type_of% getheadersWrong)
theorem filenoGetheaderRow_proven : FilenoGetheaderRow := ⟨fun _ _ W => filenoE W, fun _ _ W => getheaderE W, fun _ _ W => getheadersE W, filenoWrong, getheaderWrong, getheadersWrong⟩
def EncodeRow : Prop :=
  (∀ (U σ : Type), ValH (EncodeNamedIs (U := U) (σ := σ)) (fun i => encodeNamed i.1 i.2)) ∧
  (type_of% encodeWrong)
theorem encodeRow_proven : EncodeRow := ⟨fun _ _ => encodeE, encodeWrong⟩
def Ipv6Row : Prop :=
  (∀ (U σ : Type), ValH (Strip6Is (U := U) (σ := σ)) strip6) ∧
  (Wrap6 wrap6) ∧
  (type_of% strip6Wrong) ∧ (type_of% wrap6Wrong)
theorem ipv6Row_proven : Ipv6Row := ⟨fun _ _ => strip6E, wrap6_is, strip6Wrong, wrap6Wrong⟩
def HostportRow : Prop :=
  (∀ (U σ : Type) (d : Int), ValH (HostportIs (U := U) (σ := σ) d) (fun i => hostport d i.1 i.2)) ∧
  (type_of% hostportWrong)
theorem hostportRow_proven : HostportRow := ⟨fun _ _ d => hostportE d, hostportWrong⟩
def ValidateRow : Prop :=
  (∀ (U σ : Type), ValH (MethodIs (U := U) (σ := σ)) checkMethod) ∧
  (∀ (U σ : Type), ValH (UrlIs (U := U) (σ := σ)) checkUrl) ∧
  (type_of% methodWrong) ∧ (type_of% urlWrong)
theorem validateRow_proven : ValidateRow := ⟨fun _ _ => methodE, fun _ _ => urlE, methodWrong, urlWrong⟩
def EncodeRequestRow : Prop :=
  (∀ (U σ : Type), ValH (EncodeRequestIs (U := U) (σ := σ)) encodeRequest) ∧
  (type_of% encodeRequestWrong)
theorem encodeRequestRow_proven : EncodeRequestRow := ⟨fun _ _ => encodeRequestE, encodeRequestWrong⟩
def ConnCloseRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (U1 fun (_ : Unit) => ConnCloseIs W) (fun _ => connClose W)) ∧
  (type_of% connCloseWrong)
theorem connCloseRow_proven : ConnCloseRow := ⟨fun _ _ W => connCloseE W, connCloseWrong⟩
def SendRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (U1 (SendCIs W)) (sendC W)) ∧
  (type_of% sendWrong)
theorem sendRow_proven : SendRow := ⟨fun _ _ W => sendE W, sendWrong⟩
def TunnelRow : Prop :=
  (∀ (ω U : Type) (W : World ω U) (c : C ω U Unit), ValH (U1 fun (_ : Unit) => TunnelIs W c) (fun _ => tunnel W c)) ∧
  (type_of% tunnelWrong)
theorem tunnelRow_proven : TunnelRow := ⟨fun _ _ W c => tunnelE W c, tunnelWrong⟩
def ConnectRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (U1 fun (_ : Unit) => Connect1Is W) (fun _ => connect1 W)) ∧
  (∀ (ω U : Type) (W : World ω U), ValH (U1 fun (_ : Unit) => ConnectSIs W) (fun _ => connectS W)) ∧
  (type_of% connect1Wrong) ∧ (type_of% connectSWrong)
theorem connectRow_proven : ConnectRow := ⟨fun _ _ W => connect1E W, fun _ _ W => connectSE W, connect1Wrong, connectSWrong⟩
def ConnInitRow : Prop :=
  (∀ (U σ : Type), ValH (InitCIs (U := U) (σ := σ)) (fun i => newConn i.1 i.2)) ∧
  (∀ (ω U σ : Type) (_ : HasExt σ ω) (W : World ω U), ValH (ContextIs W) (httpsContext W)) ∧
  (∀ (ω U σ : Type) (_ : HasExt σ ω) (W : World ω U), ValH (InitSIs W) (newConnS W)) ∧
  (type_of% initCWrong) ∧ (type_of% contextWrong) ∧ (type_of% initSWrong)
theorem connInitRow_proven : ConnInitRow := ⟨fun _ _ => initCE, fun _ _ _ _ W => contextE W, fun _ _ _ _ W => initSE W, initCWrong, contextWrong, initSWrong⟩
def SetTunnelRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (SetTunnelIs W) (fun i => setTunnel W i.1 i.2.1 i.2.2)) ∧
  (∀ (ω U : Type) (W : World ω U), ValH (ProxyIs W) (fun _ => proxyHeaders W)) ∧
  (type_of% setTunnelWrong) ∧ (type_of% proxyWrong)
theorem setTunnelRow_proven : SetTunnelRow := ⟨fun _ _ W => setTunnelE W, fun _ _ W => proxyE W, setTunnelWrong, proxyWrong⟩
def PutheaderRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (PutheaderIs W) (fun i => putheader W i.1 i.2)) ∧
  (type_of% putheaderWrong)
theorem putheaderRow_proven : PutheaderRow := ⟨fun _ _ W => putheaderE W, putheaderWrong⟩
def PutrequestRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (PutrequestIs W) (fun i => putrequest W i.1 i.2.1 i.2.2.1 i.2.2.2)) ∧
  (type_of% putrequestWrong)
theorem putrequestRow_proven : PutrequestRow := ⟨fun _ _ W => putrequestE W, putrequestWrong⟩
def SendOutputRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (ReadableIs W) (fun i => forBlocks W i.1 i.2)) ∧
  (∀ (ω U : Type) (W : World ω U), ValH (U1 fun i : V U × Bool => OutputIs W i.1 i.2) (fun i => sendOutput W i.1 i.2)) ∧
  (type_of% readableWrong) ∧ (type_of% outputWrong)
theorem sendOutputRow_proven : SendOutputRow := ⟨fun _ _ W => readableE W, fun _ _ W => outputE W, readableWrong, outputWrong⟩
def EndheadersRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (EndIs W) (fun i => endheaders W i.1 i.2)) ∧
  (type_of% endWrong)
theorem endheadersRow_proven : EndheadersRow := ⟨fun _ _ W => endE W, endWrong⟩
def ContentLengthRow : Prop :=
  (LengthE (fun _ _ => contentLength)) ∧
  (type_of% lengthWrong)
theorem contentLengthRow_proven : ContentLengthRow := ⟨lengthE, lengthWrong⟩
def RequestRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (RequestIs W) (fun i => sendRequest W i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)) ∧
  (∀ (ω U : Type) (W : World ω U), ValH (RequestIs W) (fun i => request W i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)) ∧
  (type_of% requestWrong)
theorem requestRow_proven : RequestRow := ⟨fun _ _ W => requestE W, fun _ _ W => requestE' W, requestWrong⟩
def GetresponseRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), ValH (GetresponseIs W) (fun _ => getresponse W)) ∧
  (type_of% getresponseWrong)
theorem getresponseRow_proven : GetresponseRow := ⟨fun _ _ W => getresponseE W, getresponseWrong⟩
def FieldsRow : Prop := FieldRow ∧ (type_of% fieldWrong)
theorem fieldsRow_proven : FieldsRow := ⟨fieldRow, fieldWrong⟩
def ExcsRow : Prop := ExcRow ∧ (type_of% excWrong)
theorem excsRow_proven : ExcsRow := ⟨excRow, excWrong⟩
def MatchingsRow : Prop := MatchingE matching ∧ (type_of% matchingWrong)
theorem matchingsRow_proven : MatchingsRow := ⟨matchingE, matchingWrong⟩
/-- The law, and that there is an outside that it is about. -/
def ChunkedReads : Prop := ChunkedLaw ∧ LawsApply
theorem chunkedReads_proven : ChunkedReads := ⟨chunkedLaw, lawsApply⟩
/-- The law, and that there is an outside that it is about. -/
def LengthReads : Prop := LengthLaw ∧ LawsApply
theorem lengthReads_proven : LengthReads := ⟨lengthLaw, lawsApply⟩
/-- The law, and that there is an outside that it is about. -/
def WritesChunks : Prop := WritesLaw ∧ LawsApply
theorem writesChunks_proven : WritesChunks := ⟨writesLaw, lawsApply⟩

end PyLean.CoreLibs.HttpMod
