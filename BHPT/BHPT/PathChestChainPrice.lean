module
public import BHPT.PathChestDLaunch

@[expose] public section

/-! Common fixed-path census for three or more free sites.  Only the
actual eligible labels are tested, including both anchors, and every
frozen exposure is charged at its true rank. -/
namespace BHPT.PathCase.StageG.Chain
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {v g k : Nat} {G : Graph v} (C : Piece G g (k+3))

def covered (Y : List (Fin v)) : Prop := ∀ y∈Y,∃ i,y∈C.pool i

/-- Uniform scales are allowed: side-density and guest-mask discrepancies
can be included in the two factors. The full-order allowance pays every
previously installed label, including both old endpoints. -/
structure PoolWindow (w d l h : Rat) : Prop where
  w0 : 0<w
  d0 : 0<d
  l0 : 0<l
  h0 : 0<h
  pools : ∀ (i : Fin (k+3)) (Y : List (Fin v)), Y.Nodup → Y.length≤2 → covered C Y →
    l*(w*d^Y.length)+((k+5:Nat):Rat)≤((common G (C.pool (Piece.inside i)) Y).length:Rat) ∧
    ((common G (C.pool (Piece.inside i)) Y).length:Rat)≤h*(w*d^Y.length)

variable {w d l h : Rat}

theorem price_prefix (H : PoolWindow C w d l h)
    (T : Schedule (PathMenu.line (k+4)) G C.pool)
    (free : T.next⊆(C.schedule (by omega)).next) :
    T.Pricing (fun _ => w) (fun _ => d) l h := by
  let F := PathMenu.line (k+4)
  let ok (A : List (Fin (k+5))) (P : List (Fin (k+5) × Fin v)) :=
    Good F G C.pool P ∧ (A++P.map Prod.fst).Nodup ∧ A⊆(C.schedule (by omega)).next
  refine ⟨?_,Rat.le_of_lt H.l0,Rat.le_of_lt H.h0,⟨ok,⟨T.legal,T.positions,free⟩,?_,?_⟩⟩
  · intro a P
    rw [price,prod_constant]
    exact Rat.le_of_lt (Rat.mul_pos H.w0 (Rat.pow_pos H.d0))
  · intro a A P x z zx
    have n := List.nodup_cons.mp x.2.1
    exact ⟨x.1.grow F G C.pool a (fun j => n.1 (List.mem_append_right _ j)) z zx,
      (List.perm_middle (a:=a) (l₁:=A) (l₂:=P.map Prod.fst)).nodup_iff.mpr x.2.1,
      fun i m => x.2.2 (List.mem_cons_of_mem _ m)⟩
  · intro a A P x
    have n := List.nodup_cons.mp x.2.1
    have fresh : a∉P.map Prod.fst := fun m => n.1 (List.mem_append_right _ m)
    have z := x.2.2 (List.mem_cons_self (a:=a) (l:=A))
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp z
    let a := Piece.inside i
    let Y := frozenCenters F P a
    have len : Y.length≤2 := by
      simpa only [Y,frozenCenters,List.length_map,List.filter_map,Function.comp_def] using
        PathMenu.at_most_two a (P.map Prod.fst) x.1.uniqueSource
    have incl : covered C Y := by
      intro y hy
      obtain ⟨e,m,rfl⟩ := List.mem_map.mp hy
      exact ⟨e.1,x.1.eligible e (List.mem_filter.mp m).1⟩
    have r := H.pools i Y (centers_nodup a P x.1) len incl
    have f := frozen_exposure_size F a P x.1.uniqueSource fresh
    have t := legalChoices_bounds F G C.pool C.pool_distinct a P
    have hi := Rat.natCast_le_natCast.mpr t.1
    have lo := Rat.natCast_le_natCast.mpr t.2
    rw [Rat.natCast_add] at lo
    have span := Rat.natCast_le_natCast.mpr (show P.length≤(k+5) from prefix_length P x.1.uniqueSource)
    rw [price,prod_constant,f]
    change l*(w*d^Y.length)≤((legalChoices F G C.pool a P).length:Rat) ∧
      ((legalChoices F G C.pool a P).length:Rat)≤h*(w*d^Y.length)
    exact ⟨by have := r.1; grind only, Rat.le_trans hi r.2⟩


/-- The absolute denominator, with the actual free factors and
all graph factors, is positive independently of a choice of role. -/
theorem table_band (H : PoolWindow C w d l h) :
    l^(k+3)*(w^(k+3)*d^(k+4)) ≤ (((C.schedule (by omega)).table.length):Rat) ∧
    (((C.schedule (by omega)).table.length):Rat) ≤ h^(k+3)*(w^(k+3)*d^(k+4)) := by
  let T := C.schedule (by omega)
  have e : T.next.length=(k+3) := by simp only [T,Piece.schedule,List.length_map,List.length_finRange]
  have f : (exposed (PathMenu.line (k+4)) T.next (T.fixed.map Prod.fst)).length=(k+4) := by
    have all : exposed (PathMenu.line (k+4)) T.next (T.fixed.map Prod.fst) =
        (PathMenu.line (k+4)).edges := by
      apply List.filter_eq_self.mpr
      intro e he
      have a : (PathMenu.line (k+4)).Adj e.low e.high := ⟨e,he,.inl ⟨rfl,rfl⟩⟩
      have r := PathMenu.line_adj a
      have p : ended (T.fixed.map Prod.fst) e=false := by
        change ended [0,Fin.last (k+4)] e=false
        simp only [ended,decide_eq_false_iff_not,List.mem_cons,List.not_mem_nil,or_false]
        rintro ⟨l,h⟩
        rcases l with l|l <;> rcases h with h|h <;> rw [l,h] at r <;> simp at r <;> omega
      rw [p]
      simp only [Bool.not_false,Bool.and_true,ended,decide_eq_true_eq]
      exact ⟨T.complete _,T.complete _⟩
    rw [all]
    simp [PathMenu.line]
  have k := (price_prefix C H T (fun _ m => m)).estimate
  rwa [common_model,e,f] at k

theorem table_nonempty (H : PoolWindow C w d l h) :
    0 < (C.actualCandidates (by omega)).length := by
  rw [C.actualCandidates_length]
  apply Rat.natCast_pos.mp
  have m := (table_band C H).1
  have t : 0<l^(k+3)*(w^(k+3)*d^(k+4)) :=
    Rat.mul_pos (Rat.pow_pos H.l0) (Rat.mul_pos (Rat.pow_pos H.w0) (Rat.pow_pos H.d0))
  grind only

def lockPrice (k : Nat) (w d l h : Rat) (n r : Nat) := l^((k+3)-n)/(h^(k+3)*(w^n*d^r))

def fitsLock (L : List (Fin (k+5) × Fin v)) (site : Fin (k+5) → Fin v) :=
  L.all fun i => decide (site i.1=i.2)

noncomputable def lockMass (L : List (Fin (k+5) × Fin v)) :=
  (C.schedule (by omega)).uniform (fun E => fitsLock L E.toFun)

def freeRank (L : List (Fin (k+5) × Fin v)) :=
  (exposed (PathMenu.line (k+4)) (L.map Prod.fst) [0,Fin.last (k+4)]).length

theorem lock_band (H : PoolWindow C w d l h)
    (L : List (Fin (k+5) × Fin v)) (owns : L.map Prod.fst⊆(C.schedule (by omega)).next)
    (legal : Good (PathMenu.line (k+4)) G C.pool (L++C.outerSites)) :
    lockPrice k w d l h L.length (freeRank L) ≤ lockMass C L ∧
    lockMass C L ≤ lockPrice k w d h l L.length (freeRank L) := by
  let T := C.schedule (by omega)
  let U := T.freeze L owns legal
  have e : T.next.length=(k+3) := by simp only [T,Piece.schedule,List.length_map,List.length_finRange]
  have f : U.next.length=(k+3)-L.length := by
    have t := (T.freeze_reorder L owns legal).length_eq
    rw [List.length_append,List.length_map,e] at t
    change (k+3)=U.next.length+L.length at t
    omega
  have A := price_prefix C H T (fun _ m => m)
  have B := price_prefix C H U (fun _ m => (Hall.mem_without.mp m).1)
  have pos (W : Schedule (PathMenu.line (k+4)) G C.pool) :
      0 < model (price (PathMenu.line (k+4)) (fun _ => w) (fun _ => d)) W.next (W.fixed.map Prod.fst) := by
    rw [common_model]
    exact Rat.mul_pos (Rat.pow_pos H.w0) (Rat.pow_pos H.d0)
  have m := T.uniform_frozen_price L owns legal C.pool_distinct
    (fun _ => w) (fun _ => d) l h H.l0 H.h0 A B
    (Rat.mul_pos (Rat.pow_pos H.l0) (pos T)) (pos U)
    (by rw [prod_constant,prod_constant]; exact Rat.mul_pos (Rat.pow_pos H.w0) (Rat.pow_pos H.d0))
  dsimp only at m
  rw [prod_constant,prod_constant,e,f] at m
  exact m

end BHPT.PathCase.StageG.Chain
