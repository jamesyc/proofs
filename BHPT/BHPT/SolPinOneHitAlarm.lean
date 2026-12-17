module
public import BHPT.SolPinOneHitCompression

@[expose] public section

namespace BHPT.AtomPrep.PinSample.OneHitRow
open Coins Nibble TerminalMoments Meter
variable {α : Type} [DecidableEq α]

def card (S : OneHitRow α) : Card Nat :=
  ⟨1,by decide,S.onIndex,S.index_unit⟩

def block (S : OneHitRow α) : Block Nat :=
  ⟨S.indexed,[S.card],rfl⟩

theorem card_eval (S : OneHitRow α) (L : List Nat) :
    Card.eval S.block.entries L=S.indexRead L := by
  cases L with
  | nil => rfl
  | cons h L =>
    rw [show S.block.entries=[S.card] from rfl,Card.eval_head]
    unfold Card.value card indexRead
    simp only [List.head?_cons,Option.elim_some,Rat.one_mul]
    exact Rat.add_zero _

def source (S : List (OneHitRow α)) := S.map OneHitRow.original

def actual : List (OneHitRow α)→List (List α)→Rat
  | r::S,l::L => r.value l+actual S L
  | _,_=>0

theorem pushforward (S : List (OneHitRow α)) (f : Rat→Rat) :
    jointMean (Block.source (S.map block)) (fun L=>f (Block.sample (S.map block) L))=
      jointMean (source S) (fun L=>f (actual S L)) := by
  induction S generalizing f with
  | nil => rfl
  | cons B S ih =>
    change takeMean B.indexed.bank B.indexed.need
      (fun q=>jointMean (Block.source (S.map block))
        (fun L=>f (Card.eval B.block.entries q+Block.sample (S.map block) L)))=
      takeMean B.original.bank B.original.need (fun q=>jointMean (source S)
        (fun L=>f (B.value q+actual S L)))
    simp only [card_eval]
    have eq (q : List Nat) :
        jointMean (Block.source (S.map block)) (fun L=>f (B.indexRead q+Block.sample (S.map block) L))=
          jointMean (source S) (fun L=>f (B.indexRead q+actual S L)) :=
      ih (fun x=>f (B.indexRead q+x))
    rw [funext eq]
    exact B.virtual_law (fun s=>jointMean (source S) (fun L=>f (s+actual S L)))

theorem compressed_reserve (S : List (OneHitRow α)) :
    Block.reserve (S.map block)=(S.length:Rat) := by
  unfold Block.reserve
  simp only [List.map_map,Function.comp_def,block,power,card,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Rat.one_mul,Rat.add_zero,rat_sum_const]
  exact Rat.mul_one _

noncomputable def alarm (S : List (OneHitRow α)) (q : TailScale)
    (step : q.scale*4≤1/2) (burn : 32*q.scale*q.scale*(S.length:Rat)≤1/2) :
    Alarm (source S) where
  signal L := decide (q.error≤actual S L-jointMean (source S) (actual S) ∨
      q.error≤jointMean (source S) (actual S)-actual S L)
  cost := q.loss+q.loss
  rare := by
    let V := S.map block
    have fit : Block.Small V q.scale := by
      intro b mem w entry
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
      have e : w=s.card := List.mem_singleton.mp entry
      subst w
      change q.scale*(4*1)≤1/2
      rwa [Rat.mul_one]
    have center : Block.predicted V=jointMean (source S) (actual S) :=
      (Block.center_exact V).symm.trans (pushforward S id)
    have p := Block.two_sided V q fit (by rw [compressed_reserve]; exact burn)
    rw [center] at p
    let m := jointMean (source S) (actual S)
    have flow := pushforward S (fun x=>indicator (decide (q.error≤x-m ∨ q.error≤m-x)))
    exact flow ▸ p

theorem invoice (S : List (OneHitRow α)) (q : TailScale)
    (step : q.scale*4≤1/2) (burn : 32*q.scale*q.scale*(S.length:Rat)≤1/2)
    (L : List (List α)) (ok : (alarm S q step burn).signal L=false) :
    Box (actual S L-jointMean (source S) (actual S)) q.error := by
  have h := of_decide_eq_false ok
  have w := Rat.not_le.mp (fun h' => h (.inl h'))
  have b := Rat.not_le.mp (fun h' => h (.inr h'))
  exact ⟨by grind,by grind⟩

end BHPT.AtomPrep.PinSample.OneHitRow
