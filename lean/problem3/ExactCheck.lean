import Ledger
import ProjectStart

namespace GridWalk.Ledger
open Compact Gates Shadow Distance

def nearStart (p : Nat) := p == 24 || p == 34

def trapped (s : Position) :=
  !nearStart s.v && (Packed.get s.m 24 == 0 || Packed.get s.m 24 == 34) &&
  s.rem + tally nearStart s.ps > (Packed.get s.m 34 != 0).toNat

def strengthen (m : Nat) (s : Position) := if trapped s then m ||| 32 else m

def blank (v m : Nat) : East := ⟨m,⟨v,0,[],0,[101,104,106]⟩⟩

def late (m b : Nat) (s : Position) :=
  m == 31 && !board s.v && b <= taxi s.v 52 + 27 && b <= taxi s.v 44 + 26 &&
  same (project m s) (blank (zone s.v) 31)

def normalize (m : Nat) (s : Position) : East :=
  ⟨m,{s with ps := sort s.ps}⟩

def exactTest (t right : Table) (nr : Nat) (left : Table) (nl b mask v ref : Nat)
    (s : Position) :=
  let m := after mask (zone v) (zone s.v)
  let r := project (strengthen m s) s
  if ref == 0 then
    !s.goals.isEmpty && (b == 0 || late m b s || !possible t r b)
  else if ref < 8388608 then matchRow left nl b (ref-1) (normalize m s)
  else matchRow right nr b (ref-8388609) r

def exactCheck (t right : Table) (nr : Nat) (left : Table) (nl i wire : Nat) :=
  let s := raw left i
  let r := decode s
  let b := budget s
  !r.pos.goals.isEmpty && (b == 0 ||
      linked (exactTest t right nr left nl (b-1) r.task r.pos.v) wire (succ r.pos))

end GridWalk.Ledger
