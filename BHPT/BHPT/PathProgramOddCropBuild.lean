module
public import BHPT.PathProgramLaunchRoster
public import BHPT.PathProgramOddAllPairs

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG CPanel CPrecharge PinColor PinMerge
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {ζ ε π : Rat}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
local notation "N" => (hostOrder n)
local notation "V" => Fin (hostOrder n)

omit A in
theorem fourth_odd_radius {m : Nat} (large : 33^4≤m) : fourthUp m+12≤oddRadius m := by
  let r := m.sqrt.sqrt
  have r0 : 32≤r := by
    apply Classical.byContradiction
    intro h
    have s : fourthUp m≤32 := by dsimp [fourthUp,r] at *;omega
    exact (by decide : ¬33^4≤32^4) (Nat.le_trans large (Nat.le_trans (fourth_up m) (Nat.pow_le_pow_left s 4)))
  have p := Nat.mul_le_mul_right r (show 4≤r by omega)
  have q := Nat.le_trans p (Nat.sqrt_le m.sqrt)
  change r+1+12≤m.sqrt+1
  omega

omit A in
theorem odd_long_room (big : (400*(2*U.f))^2≤N) :
    1+2*(12*oddRadius N)<U.long n := by
  have f0 : 0<U.f := U.positive.2.2.2
  have fN : U.f≤N := by
    apply Nat.le_trans _ big
    rw [Nat.pow_two]
    exact Nat.le_trans (show U.f≤400*(2*U.f) by omega)
      (Nat.le_mul_of_pos_left _ (by omega))
  have bound : N≤(2*U.f)*(U.long n) := by
    have hp : 1≤N/U.f := (Nat.le_div_iff_mul_le f0).mpr (by simpa only [Nat.one_mul] using fN)
    have q := Nat.div_add_mod N U.f
    have m := Nat.mod_lt N f0
    have j := Nat.mul_le_mul_left U.f hp
    have k : (2*U.f)*(U.long n)=2*(U.f*(N/U.f)) := by unfold Orders.long;ac_rfl
    rw [k]
    omega
  have b := odd_density_margin (show 0<2*U.f by omega) big bound
  have r := oddRadius_pos N
  omega

private theorem active_rows (i : Fin g) (k0 : 0<(A.C i).count) : i∈A.rows.rows := by
  apply A.rows.active
  rwa [←(A.counts i).1]

private theorem group_room (i : Fin g) (row : i∈A.rows.rows) :
    U.long n≤(A.C i).count := by
  have l := (U.row_sizes A.big).2.2.2.2.1
  rw [(A.counts i).1]
  rcases List.mem_append.mp row with h₀|h₂
  · rcases List.mem_append.mp h₀ with h₀|h₁
    · rw [(A.rows.in_first h₀).1,A.keep.2.1];omega
    · exact Nat.le_of_eq ((A.rows.in_second h₁).1.trans A.second).symm
  · rw [(A.rows.in_third h₂).1,A.keep.2.1];omega

noncomputable def launch_fallback : CropAddress A.C := by
  have n0 : 0<A.rows.first.length := by
    rw [A.first]
    have r := (U.row_sizes A.big).2.1
    omega
  let i := A.rows.first.get ⟨0,n0⟩
  have row : i∈A.rows.first := List.get_mem ..
  have c : (A.C i).count=U.rows n := (A.counts i).1.trans ((A.rows.in_first row).1.trans A.keep.2.1)
  have h := (U.row_sizes A.big).2.2.1
  exact ⟨i,⟨0,by omega⟩⟩

noncomputable def odd_crop_from_paid {I J : Exterior A.C n} (same : J.image=I.image)
    {o : V} {raw : Fin g→V→Bool} (H : OddHallInput J o raw)
    (named : H.Z=A.rows.third.filter (fun i=>raw i o))
    (closed : ∀ i x,¬(A.C i).cutInterior x→raw i (J.image i x)=false)
    (cap : ∀ x y,x≠y→(tickets A.C).countP (actualPairHit I x y)≤fourthUp N+11)
    (bigQ : 33^4≤N) (bigL : (400*(2*U.f))^2≤N) {den : Nat}
    (den0 : 0<den) (large : (400*den)^2≤N)
    (road : ∀ i : Fin g,∀ X : List V,X.Nodup→X.length≤2→(∀ x∈X,x≠o)→
      N≤den*(PathMenu.eligible (k:=0) J.residual (fun _=>raw i) 0 X).length) :
    OddCropInput H A.rows.first := by
  have rows : A.rows.rows.length≤N := A.keep.2.1 ▸ (Nat.div_le_self _ _)
  refine ⟨A.firstUnique,A.rows.rows,rows,?_,?_,fun i x=>List.mem_append_left _ (List.mem_append_left _ x),
    U.long n,A.group_room,closed,A.launch_fallback,odd_long_room bigL,?_,den,den0,large,road⟩
  · intro i m
    obtain ⟨⟨a,_⟩,_⟩ := (OddActual.anchored_mem J o i).mp m
    exact A.active_rows i (Nat.zero_lt_of_lt a.isLt)
  · intro i m
    rw [named] at m
    exact List.mem_append_right _ (List.mem_filter.mp m).1
  · intro x
    have q := all_ticket_pairs_paid same o x cap
    exact Nat.le_trans (Nat.succ_le_succ q) (fourth_odd_radius bigQ)

end BHPT.AtomPrep.Parity.PathOpening
