module
public import BHPT.PathDLinear

@[expose] public section

/-! Apply the same signed map once per distinct queried index. A mixed
word moves one site at a time from the left factor to the right; every
input count used is an original C statistic with the same index set. -/
namespace BHPT.PathCase.StageG.DLaw
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {s b : Nat}
def body (f : Fin b → Role→Rat) (A : List (Site b)) :=
  (A.map fun x => f x.2 x.1).prod

def paired (f : Fin s→Fin b→Role→Rat) (p : Rat) (A B : List (Site b)) :=
  ((List.finRange s).map fun i =>
    body (fun x => thin p (f i x)) A * body (f i) B).sum

private theorem step (f : Fin s→Fin b→Role→Rat) (p : Rat)
    (x : Fin b) (c : Role) (A B : List (Site b)) :
    paired f p ((c,x)::A) B =
    thin p (fun r => paired f p A ((r,x)::B)) c := by
  let u := fun i r => body (fun y => thin p (f i y)) A * body (f i) ((r,x)::B)
  change _ = thin p (fun r => ((List.finRange s).map fun i => u i r).sum) c
  rw [←thin_sum]
  unfold paired
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have eq : u i = fun r => f i x r * (body (fun y => thin p (f i y)) A * body (f i) B) := by
    funext r
    simp only [u,body,List.map_cons,List.prod_cons]
    grind only
  rw [eq,thin_scale]
  simp only [body,List.map_cons,List.prod_cons,Rat.mul_assoc]

private theorem target_step (δ : Role→Rat) (p : Rat) (x : Fin b) (c : Role)
    (A B : List (Site b)) :
    guestProduct s (thin p δ) ((c,x)::A) * body (fun _ => δ) B =
    thin p (fun r => guestProduct s (thin p δ) A * body (fun _ => δ) ((r,x)::B)) c := by
  have e :
      (fun r => guestProduct s (thin p δ) A * body (fun _ => δ) ((r,x)::B)) =
      (fun r => δ r*(guestProduct s (thin p δ) A * body (fun _ => δ) B)) := by
    funext r
    simp only [body,List.map_cons,List.prod_cons]
    grind only
  rw [e,thin_scale]
  simp only [guestProduct,List.map_cons,List.prod_cons,Rat.mul_assoc]

private theorem swivel {A B : List (Site b)} {c : Role} {x : Fin b}
    (ok : SignedWord (((c,x)::A)++B)) (r : Role) :
    SignedWord (A++(r,x)::B) := by
  obtain ⟨len,uniq⟩ := ok
  constructor
  · simp only [List.length_append,List.length_cons] at len ⊢
    omega
  · simp only [List.map_append,List.map_cons] at uniq ⊢
    exact List.perm_middle.symm.nodup uniq

private theorem parts {p ξ : Rat} (p0 : 0≤p) (p1 : p≤1) (e0 : 0≤ξ)
    {f : Fin s→Fin b→Role→Rat} {δ : Role→Rat}
    (obs : ∀ W, SignedWord W →
      Near (((List.finRange s).map fun i => body (f i) W).sum) (guestProduct s δ W) ξ)
    (A B : List (Site b)) (ok : SignedWord (A++B)) :
    Near (paired f p A B)
      (guestProduct s (thin p δ) A * body (fun _ => δ) B) (((2^A.length:Nat):Rat)*ξ) := by
  induction A generalizing B with
  | nil =>
    have h := obs B ok
    simp only [paired,guestProduct,body,List.map_nil,List.prod_nil,
      List.length_nil,Nat.pow_zero,Rat.natCast_ofNat,Rat.one_mul] at h ⊢
    rw [Rat.mul_comm (s:Rat)]
    exact h
  | cons u A ih =>
    obtain ⟨c,x⟩ := u
    rw [step,target_step,List.length_cons,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat]
    have e := Rat.mul_nonneg (Rat.natCast_nonneg (a:=2^A.length)) e0
    exact (thin_near p0 p1 e (fun r => ih ((r,x)::B) (swivel ok r)) c).grow (by grind only)

theorem signed_words {p ξ : Rat} (p0 : 0≤p) (p1 : p≤1) (e0 : 0≤ξ)
    {f : Fin s→Fin b→Role→Rat} {δ : Role→Rat}
    (obs : ∀ W, SignedWord W →
      Near (((List.finRange s).map fun i => body (f i) W).sum) (guestProduct s δ W) ξ)
    (A : List (Site b)) (ok : SignedWord A) :
    Near (((List.finRange s).map fun i => body (fun x => thin p (f i x)) A).sum)
      (guestProduct s (thin p δ) A) (16*ξ) := by
  have z := parts p0 p1 e0 obs A [] (by simpa)
  have m : ((2^A.length:Nat):Rat) ≤16 :=
    by
    have a : (2^A.length:Nat) ≤ 2^4 := Nat.pow_le_pow_right (by decide) ok.1
    exact Rat.natCast_le_natCast.mpr (show 2^A.length≤16 from a)
  have e : body (b:=b) (fun _ => δ) []=1 := rfl
  simp only [paired,show ∀ i,body (f i) []=1 from fun _ => rfl,e,Rat.mul_one] at z
  exact z.grow (Rat.mul_le_mul_of_nonneg_right m e0)

end BHPT.PathCase.StageG.DLaw
