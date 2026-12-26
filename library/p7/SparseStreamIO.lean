open ORProof.SparseStream ORProof.SparseBytes

-- Binary input preserves invalid bytes, CR, blank lines and the final line.
-- A physical line may cross any number of reads.
def parseStream (path : System.FilePath) : IO Model := do
  let h ← IO.FS.Handle.mk path .read
  let mut q := initial
  let mut line := ByteArray.empty
  let mut batch := #[]
  repeat
    let block ← h.read 65536
    let eof := block.isEmpty
    let bytes := if eof then block.push 10 else block
    for b in bytes do
      if b == 10 then
        let some text := String.fromUTF8? line | throw (IO.userError "invalid ASCII")
        line := ByteArray.empty
        for t in ORProof.RawMps.tokenize text do
          batch := batch.push t
        if batch.size >= 512 then
          q ← IO.ofExcept (feed q batch.toList)
          batch := #[]
      else
        unless b == 13 || (32 ≤ b && b ≤ 126) do throw (IO.userError "expected ASCII MPS")
        line := line.push b
    if eof then break
  q ← IO.ofExcept (feed q batch.toList)
  IO.ofExcept (finish q >>= ORProof.SparseBytes.compile)
