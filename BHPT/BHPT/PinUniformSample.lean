module
public import BHPT.NibblePairCharge
public import BHPT.TerminalTransfer

@[expose] public section

namespace BHPT.AtomPrep.PinSample

open Coins Nibble TerminalMoments
variable {α : Type} [DecidableEq α]

/-- Uniform without-replacement sampling of an ordered prefix from
the actual list of selected pin sites. The empty-case default is never
read when the requested prefix fits. -/
def takeMean (A : List α) (n : Nat) (f : List α→Rat) : Rat :=
  match n,A with
  | 0,_ => f []
  | _+1,[] => f []
  | n+1,a::L =>
    (((a::L).length:Rat)⁻¹)*(((a::L).map (fun x => takeMean ((a::L).erase x) n (fun U => f (x::U)))).sum)

theorem prefix_round (A : List α) (r : Nat) (f : List α→Rat) (h : A≠[]) :
    takeMean A (r+1) f=(A.length:Rat)⁻¹*(A.map (fun x => takeMean (A.erase x) r (fun B => f (x::B)))).sum := by
  cases A with
  | nil => exact False.elim (h rfl)
  | cons x A => rfl

theorem uniform_const (A : List α) (n : Nat) (c : Rat) :
    takeMean A n (fun _ => c)=c := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    cases A with
    | nil => rfl
    | cons a A =>
      rw [prefix_round _ _ _ (by simp),List.map_congr_left (fun x _ => ih ((a::A).erase x)),rat_sum_const]
      have eq := Rat.inv_mul_cancel (((a::A).length):Rat)
        (Rat.ne_of_gt (Rat.natCast_pos.mpr (by simp)))
      rw [←Rat.mul_assoc,eq,Rat.one_mul]

theorem uniform_agreement (A : List α) (n : Nat) (nd : A.Nodup) (fit : n≤A.length)
    {f g : List α→Rat}
    (equal : ∀ L,L.length=n→L.Nodup→L ⊆ A→f L=g L) :
    takeMean A n f=takeMean A n g := by
  induction n generalizing A f g with
  | zero => exact equal [] rfl (by simp) (by simp)
  | succ n ih =>
    have live : A≠[] := fun h => by simp [h] at fit
    rw [prefix_round _ _ _ live,prefix_round _ _ _ live]
    apply congrArg (((A.length:Rat)⁻¹)*·)
    apply congrArg List.sum
    apply List.map_congr_left
    intro x xA
    apply ih (A.erase x) (nd.erase _) (by rw [List.length_erase_of_mem xA]; omega)
    intro B e no sub
    exact equal (x::B) (by simp [e]) (List.nodup_cons.mpr
      ⟨fun h => nd.not_mem_erase (sub h),no⟩)
      (fun z hz => (List.mem_cons.mp hz).elim (fun h => h.symm ▸ xA)
        (fun k => List.mem_of_mem_erase (sub k)))

theorem uniform_add (A : List α) (n : Nat) (f g : List α→Rat) :
    takeMean A n (fun L => f L+g L)=takeMean A n f+takeMean A n g := by
  induction n generalizing A f g with
  | zero => rfl
  | succ n ih =>
    cases A with
    | nil => rfl
    | cons a A =>
      rw [prefix_round _ _ _ (by simp),prefix_round _ _ _ (by simp),prefix_round _ _ _ (by simp)]
      rw [List.map_congr_left (fun x _ => ih ((a::A).erase x) (fun U => f (x::U)) (fun U => g (x::U))),
        rat_sum_map_add,Rat.mul_add]

theorem uniform_scale (A : List α) (n : Nat) (c : Rat) (f : List α→Rat) :
    takeMean A n (fun L => c*f L)=c*takeMean A n f := by
  induction n generalizing A f with
  | zero => rfl
  | succ n ih =>
    cases A with
    | nil => rfl
    | cons a A =>
      rw [prefix_round _ _ _ (by simp),prefix_round _ _ _ (by simp)]
      rw [List.map_congr_left (fun x _ => ih ((a::A).erase x) (fun U => f (x::U))),
        rat_sum_map_scale]
      grind

theorem uniform_sum (A : List α) (n : Nat) (P : List β) (f : β→List α→Rat) :
    takeMean A n (fun L => (P.map (fun x => f x L)).sum)=
    (P.map (fun x => takeMean A n (f x))).sum := by
  induction P with
  | nil => exact uniform_const A n 0
  | cons x P ih => simp only [List.map_cons,List.sum_cons,uniform_add,ih]

def atSlot (x : α) (j : Nat) (A : List α) : Rat := indicator (decide (A[j]?=some x))

theorem outside_slot_zero (A : List α) (n : Nat) (nd : A.Nodup) (fit : n≤A.length)
    (x : α) (outside : x∉A) (j : Nat) :
    takeMean A n (atSlot x j)=0 := by
  rw [uniform_agreement A n nd fit (g := fun _ => 0) ?_,uniform_const]
  intro B e no sub
  have D : ¬B[j]?=some x := fun h => outside (sub (List.mem_iff_getElem?.mpr ⟨j,h⟩))
  simp [atSlot,indicator,D]

private theorem exactly_one (A : List α) {x : α} (nd : A.Nodup) (hx : x∈A) :
    (A.map (fun a => indicator (decide (a=x)))).sum=1 := by
  have P : (A.filter fun a => decide (a=x)).Perm [x] :=
    (List.perm_ext_iff_of_nodup (nd.filter _) (by simp)).mpr
      (fun a => by
        simp only [List.mem_filter,decide_eq_true_eq,List.mem_singleton]
        exact ⟨And.right,fun e => ⟨e.symm ▸ hx,e⟩⟩)
  have E : (fun a => indicator (decide (a=x)))=(fun a => if (decide (a=x)) then (1:Rat) else 0) := rfl
  rw [E,←sum_filter_as_ite,rat_sum_perm P]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]

private theorem except_one (A : List α) {x : α} (nd : A.Nodup) (hx : x∈A) (c : Rat) :
    (A.map (fun a => if a=x then 0 else c)).sum=((A.length-1:Nat):Rat)*c := by
  have P : (A.filter (fun a => decide (a≠x))).Perm (A.erase x) :=
    (List.perm_ext_iff_of_nodup (nd.filter _) (nd.erase _)).mpr
      (fun a => by
        rw [List.mem_filter,decide_eq_true_eq]
        by_cases eq : a=x
        · subst a
          exact ⟨fun k => False.elim (k.2 rfl),fun h => False.elim (nd.not_mem_erase h)⟩
        · exact ⟨fun k => (List.mem_erase_of_ne eq).mpr k.1,
            fun k => ⟨(List.mem_erase_of_ne eq).mp k,eq⟩⟩)
  have F : (fun a => if a=x then (0:Rat) else c)=(fun a => if decide (a≠x) then c else 0) := by
    funext a
    by_cases e : a=x <;> simp [e]
  rw [F,←sum_filter_as_ite,rat_sum_perm P,rat_sum_const,List.length_erase_of_mem hx]

/-- Every actual surviving site has precisely the uniform marginal
at each real pin index. Sampling is joint and injective; no
independent placement of pins is asserted. -/
theorem slot_uniform (A : List α) (n j : Nat) (nd : A.Nodup) (fit : n≤A.length)
    (jlt : j<n) {x : α} (hx : x∈A) :
    takeMean A n (atSlot x j)=(A.length:Rat)⁻¹ := by
  induction n generalizing A j with
  | zero => omega
  | succ n ih =>
    have alive := List.ne_nil_of_mem hx
    rw [prefix_round _ _ _ alive]
    cases j with
    | zero =>
      have h (a : α) (_ : a∈A) : takeMean (A.erase a) n (fun B => atSlot x 0 (a::B))=
          indicator (decide (a=x)) := by
        simp only [atSlot,List.getElem?_cons_zero,Option.some.injEq,uniform_const]
      rw [List.map_congr_left h,exactly_one A nd hx,Rat.mul_one]
    | succ j =>
      have h (a : α) (ha : a∈A) :
          takeMean (A.erase a) n (fun B => atSlot x (j+1) (a::B))=
          if a=x then 0 else (((A.length-1:Nat):Rat))⁻¹ := by
        have cap : n≤(A.erase a).length := by rw [List.length_erase_of_mem ha]; omega
        change takeMean (A.erase a) n (atSlot x j)=_
        by_cases eq : a=x
        · subst a
          rw [ite_eq_left rfl]
          exact outside_slot_zero _ _ (nd.erase _) cap x nd.not_mem_erase j
        · rw [ite_eq_right eq,ih _ j (nd.erase _) cap (by omega) ((List.mem_erase_of_ne (Ne.symm eq)).mpr hx),
            List.length_erase_of_mem ha]
      rw [List.map_congr_left h,except_one A nd hx]
      have K : 0<A.length-1 := by omega
      rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr K)),Rat.mul_one]

end BHPT.AtomPrep.PinSample
