module
public import BHPT.SmallCoreMaskPaperInterface

@[expose] public section

/-! Higher-order mask tests still read disjoint literal groups. The
support budget may grow with the tested intersection order, but the
bounded-difference width at a given address remains two. -/
namespace BHPT.SmallCore.MaskCoins.Wide
open SafePairs MaskGram
variable {b q r : Nat}

structure ReadCheck (b q r : Nat) where
  terms : List (Coins.TestTerm (Addr b q))
  unique : (terms.flatMap fun t => t.bits.map Prod.fst).Nodup
  room : (terms.flatMap fun t => t.bits.map Prod.fst).length≤r
  cap : ∀ t∈terms,t.weight≤2

namespace ReadCheck

def fromBasic (t : Check b q) (space : 44*q≤r) : ReadCheck b q r :=
  ⟨t.terms,t.disjointRead,Nat.le_trans t.readBudget space,t.weightCap⟩

variable (T : ReadCheck b q r)

def reads : List (Addr b q) := T.terms.flatMap fun t => t.bits.map Prod.fst

def width (a : Addr b q) : Rat := if a∈T.reads then 2 else 0

def observed (negative : Bool) (ω : Addr b q→Bool) : Rat :=
  if negative then -(Coins.score T.terms ω) else Coins.score T.terms ω

theorem basic_observed (t : Check b q) (space : 44*q≤r) (negative : Bool) :
    (fromBasic t space).observed negative=t.observed negative := rfl

theorem sensitivity_le (a : Addr b q) : Coins.sensitivity T.terms a≤T.width a := by
  let n := if a∈T.reads then (1:Nat) else 0
  have reached : (T.terms.filter fun t => t.inspects a).length≤n :=
    Check.inspected_length T.terms T.unique a
  have h := Coins.sensitivity_cardinal T.terms a (by decide : (0:Rat)≤2) T.cap reached
  unfold width n at *
  by_cases hit : a∈T.reads <;> simp [hit,Rat.zero_mul,Rat.one_mul] at h ⊢ <;> exact h

theorem read_width (negative : Bool) (a : Addr b q) :
    Coins.HasWidth (T.observed negative) a (T.width a) := by
  intro ω
  have h := Coins.score_has_width T.terms a ω
  have cap := T.sensitivity_le a
  cases negative <;> simp only [observed,Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem width_le (a : Addr b q) : T.width a≤2 := by
  unfold width
  split <;> decide

theorem variance_on_reads (s : Rat) :
    (tape b q |>.map (fun a => 2*(s*T.width a)*(s*T.width a))).sum=
      (T.reads.length:Rat)*(2*(s*2)*(s*2)) := by
  let f := fun _ : Addr b q => 2*(s*2)*(s*2)
  have shape (a : Addr b q) :
      2*(s*T.width a)*(s*T.width a)=if a∈T.reads then f a else 0 := by
    by_cases hit : a∈T.reads <;> simp [width,hit,f,Rat.mul_zero]
  have p : ((tape b q).filter fun a => decide (a∈T.reads)).Perm T.reads :=
    (List.perm_ext_iff_of_nodup ((tape_nodup _ _).filter _) T.unique).mpr
      (by
        intro a
        simp only [List.mem_filter,decide_eq_true_eq]
        exact ⟨fun h => h.2,fun h => ⟨tape_mem a,h⟩⟩)
  change rowMass (tape b q) _=_
  rw [rowMass_congr _ _ _ (fun a _ => shape a)]
  have eq : rowMass (tape b q) (fun a => if a∈T.reads then f a else 0)=
      rowMass ((tape b q).filter fun a => decide (a∈T.reads)) f := by
    rw [rowMass_filter]
    simp only [decide_eq_true_eq]
  rw [eq,rowMass_perm p,rowMass_const,Rat.mul_comm]

def tail (negative : Bool) (s e : Rat) (p : Nat) (s0 : 0≤s) (e0 : 0≤e) (p0 : 0<p) :
    Coins.TailTest (Addr b q) :=
  ⟨T.observed negative,T.width,s,e,p,s0,e0,p0⟩

theorem tail_certified (negative : Bool) (s e : Rat) (p : Nat) (s0 : 0≤s) (e0 : 0≤e) (p0 : 0<p)
    (scaled : s*2≤(1:Rat)/2) (variance : (r:Rat)*(2*(s*2)*(s*2))≤(1:Rat)/2) :
    (T.tail negative s e p s0 e0 p0).Certified (tape b q) := by
  refine ⟨fun a _ => T.read_width negative a,fun a _ =>
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (T.width_le a) s0) scaled,?_⟩
  change (List.map (fun a => 2*(s*T.width a)*(s*T.width a)) (tape b q)).sum≤_
  rw [T.variance_on_reads]
  have pos : 0≤s*2 := Rat.mul_nonneg s0 (by decide)
  have sq : 0≤2*(s*2)*(s*2) := Rat.mul_nonneg (Rat.mul_nonneg (by decide) pos) pos
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr T.room) sq) variance

end ReadCheck

def hostTerm (I : List (Fin b)) (x : Fin q) : Coins.TestTerm (Addr b q) :=
  ⟨I.map (fun i => ((i,x),true)),1,by decide⟩

theorem hostTerm_reads (I : List (Fin b)) (x : Fin q) :
    (hostTerm I x).bits.map Prod.fst=I.map (fun i => (i,x)) := by
  simp only [hostTerm,List.map_map,Function.comp_def]

theorem hostTerm_nodup (I : List (Fin b)) (id : I.Nodup) (x : Fin q) :
    ((hostTerm I x).bits.map Prod.fst).Nodup := by
  rw [hostTerm_reads]
  exact List.pairwise_map.mpr (id.imp (fun ne eq => ne (columnInjective x eq)))

theorem host_groups_nodup (I : List (Fin b)) (ind : I.Nodup) (Y : List (Fin q)) (ynd : Y.Nodup) :
    (Y.flatMap fun x => (hostTerm I x).bits.map Prod.fst).Nodup := by
  induction Y with
  | nil => exact List.nodup_nil
  | cons x Y ih =>
    rw [List.flatMap_cons]
    have h := List.nodup_cons.mp ynd
    refine List.nodup_append.mpr ⟨hostTerm_nodup I ind x,ih h.2,?_⟩
    intro a am c cm eq
    obtain ⟨y,ym,cy⟩ := List.mem_flatMap.mp cm
    rw [hostTerm_reads] at am cy
    obtain ⟨i,_,ie⟩ := List.mem_map.mp am
    obtain ⟨j,_,je⟩ := List.mem_map.mp cy
    have same : x=y := congrArg Prod.snd (ie.trans (eq.trans je.symm))
    exact h.1 (same.symm ▸ ym)

theorem host_groups_length (I : List (Fin b)) (Y : List (Fin q)) :
    (Y.flatMap fun x => (hostTerm I x).bits.map Prod.fst).length=I.length*Y.length := by
  simp only [List.length_flatMap,hostTerm_reads,List.length_map,DegreeLedger.sum_map_const]

def intersect (I : List (Fin b)) (ind : I.Nodup) (space : I.length*q≤r) : ReadCheck b q r where
  terms := (List.finRange q).map (hostTerm I)
  unique := by
    rw [List.flatMap_map]
    exact host_groups_nodup I ind _ (List.nodup_finRange _)
  room := by
    rw [List.flatMap_map]
    change ((List.finRange q).flatMap (fun x => (hostTerm I x).bits.map Prod.fst)).length≤r
    rw [host_groups_length,List.length_finRange]
    exact space
  cap := by
    intro t h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact (by decide : (1:Rat)≤2)

def commonCount (I : List (Fin b)) (M : Fin b→Fin q→Bool) : Rat :=
  rowMass (List.finRange q) (fun x => Coins.indicator (I.all (fun i => M i x)))

theorem intersect_observed (I : List (Fin b)) (ind : I.Nodup) (space : I.length*q≤r)
    (ω : Addr b q→Bool) : (intersect I ind space).observed false ω=commonCount I (project ω) := by
  change (((List.finRange q).map (hostTerm I)).map (fun t => t.score ω)).sum=_
  rw [List.map_map]
  change rowMass (List.finRange q) (fun x => (hostTerm I x).score ω)=_
  unfold commonCount
  apply rowMass_congr
  intro x _
  simp [Coins.TestTerm.score,Coins.takes,hostTerm,Coins.validBit,project,Function.comp_def,Rat.one_mul]

theorem intersect_expected (I : List (Fin b)) (ind : I.Nodup) (space : I.length*q≤r) (σ : Rat) :
    Coins.expectation (fun _ => σ) (tape b q) ((intersect I ind space).observed false)=
      (q:Rat)*σ^I.length := by
  let terms := (List.finRange q).map (hostTerm I)
  have form : (intersect I ind space).observed false=
      (fun ω => (terms.map fun t => t.score ω).sum) := rfl
  rw [form,Coins.expectation_sum]
  simp only [terms,List.map_map,Function.comp_def]
  have each (x : Fin q) : Coins.expectation (fun _ => σ) (tape b q) (hostTerm I x).score = σ^I.length := by
    rw [Check.term_mean σ _ (hostTerm_nodup I ind x) (by intro z h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; rfl)]
    simp [hostTerm,Rat.one_mul]
  change rowMass (List.finRange q) _=_
  rw [rowMass_congr _ _ _ (fun x _ => each x),rowMass_const,List.length_finRange]
  exact Rat.mul_comm _ _

def words (b : Nat) : Nat→List (List (Fin b))
  | 0 => [[]]
  | j+1 => (List.finRange b).flatMap fun i => (words b j).map (i::·)

theorem words_member {j : Nat} (I : List (Fin b)) (h : I.length=j) : I∈words b j := by
  induction I generalizing j with
  | nil => simp at h; subst j; simp [words]
  | cons i I ih =>
    subst j
    apply List.mem_flatMap.mpr
    exact ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨I,ih rfl,rfl⟩⟩

theorem words_exact (b j : Nat) : (words b j).length=b^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [words,List.length_flatMap,List.length_map,DegreeLedger.sum_map_const,List.length_finRange,
      ih,Nat.pow_succ]

/-- All ordered distinct row lists of exactly one specified length.
Only the length chosen from the current block's actual load profile is needed. -/
def distinctWords (b k : Nat) : List {I : List (Fin b) // I.length=k ∧ I.Nodup} :=
  ((words b k).filter fun I => decide (I.length=k ∧ I.Nodup)).attachWith _ (fun I h => by
    simp only [List.mem_filter,decide_eq_true_eq] at h
    exact h.2)

theorem distinct_words_member {I : List (Fin b)} {k : Nat} (h : I.length=k ∧ I.Nodup) :
    (⟨I,h⟩ : {I : List (Fin b) // I.length=k ∧ I.Nodup})∈distinctWords b k := by
  rw [distinctWords,List.mem_attachWith]
  exact List.mem_filter.mpr ⟨words_member _ h.1,decide_eq_true h⟩

theorem distinct_words_length (b k : Nat) : (distinctWords b k).length≤b^k := by
  rw [distinctWords,List.length_attachWith,←words_exact]
  exact List.length_filter_le _ _

end BHPT.SmallCore.MaskCoins.Wide
