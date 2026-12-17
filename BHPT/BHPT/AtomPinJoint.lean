module
public import BHPT.PinConditionalNormalize

@[expose] public section

/-! The joint sample takes independent ordered injections into the entire
actual surviving fibre at each hub.  An outcome contains precisely the
used copies; its legality is consumed by the original physical rejoin. -/
namespace BHPT.AtomPrep.PinSample

open Coins Nibble
variable {α : Type} [DecidableEq α]

structure Fibre (α : Type) where
  bank : List α
  need : Nat
  distinct : bank.Nodup
  enough : need≤bank.length

def Fibre.Legal (S : Fibre α) (q : List α) : Prop :=
  q.length=S.need ∧ q.Nodup ∧ q⊆S.bank

inductive Joint : List (Fibre α)→List (List α)→Prop
  | nil : Joint [] []
  | cons {S B q t} : S.Legal q→Joint B t→Joint (S::B) (q::t)

omit [DecidableEq α] in
theorem Joint.length {B : List (Fibre α)} {L : List (List α)} (h : Joint B L) :
    L.length=B.length := by induction h <;> simp_all

omit [DecidableEq α] in
theorem Joint.index {B : List (Fibre α)} {L : List (List α)} (h : Joint B L)
    (i : Nat) (hi : i<B.length) :
    B[i].Legal (L[i]'(h.length.symm ▸ hi)) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons q r ih =>
    cases i with
    | zero => exact q
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

def jointMean (B : List (Fibre α)) (f : List (List α)→Rat) : Rat :=
  match B with
  | [] => f []
  | S::B => takeMean S.bank S.need (fun q => jointMean B (fun L => f (q::L)))

theorem joint_const (B : List (Fibre α)) (c : Rat) : jointMean B (fun _ => c)=c := by
  induction B with
  | nil => rfl
  | cons S B ih =>
    simp only [jointMean,ih,uniform_const]

theorem joint_add (B : List (Fibre α)) (f g : List (List α)→Rat) :
    jointMean B (fun L => f L+g L)=jointMean B f+jointMean B g := by
  induction B generalizing f g with
  | nil => rfl
  | cons S B ih =>
    simp only [jointMean,ih,uniform_add]

theorem joint_scale (B : List (Fibre α)) (c : Rat) (f : List (List α)→Rat) :
    jointMean B (fun L => c*f L)=c*jointMean B f := by
  induction B generalizing f with
  | nil => rfl
  | cons S B ih =>
    simp only [jointMean,ih,uniform_scale]

theorem joint_mono {B : List (Fibre α)} {f g : List (List α)→Rat}
    (h : ∀ L,Joint B L→f L≤g L) : jointMean B f≤jointMean B g := by
  induction B generalizing f g with
  | nil => exact h [] .nil
  | cons S B ih =>
    unfold jointMean
    apply uniform_mono S.distinct S.enough
    intro q len no inc
    apply ih
    intro L s
    exact h _ (.cons ⟨len,no,inc⟩ s)

theorem joint_agree {B : List (Fibre α)} {f g : List (List α)→Rat}
    (h : ∀ L,Joint B L→f L=g L) : jointMean B f=jointMean B g :=
  Rat.le_antisymm
    (joint_mono (fun L w => by simp only [h L w,Rat.le_refl]))
    (joint_mono (fun L w => by simp only [h L w,Rat.le_refl]))

theorem joint_positive {B : List (Fibre α)} (f : List (List α)→Rat)
    (pos : 0<jointMean B f) : ∃ L,Joint B L ∧ 0<f L := by
  by_cases H : ∃ L,Joint B L ∧ 0<f L
  · exact H
  · have z := joint_mono (f:=f) (g:=fun _ => 0) (fun L h => Rat.not_lt.mp (fun p => H ⟨L,h,p⟩))
    rw [joint_const] at z
    exact False.elim ((Rat.not_lt.mpr z) pos)

def fibreProduct (f : List (List α→Rat)) (L : List (List α)) : Rat :=
  match f,L with
  | g::f,a::L => g a*fibreProduct f L
  | _,_ => 1

/-- Factorization is only across distinct hubs, never across
pin positions in the same injection. -/
theorem joint_fibre_product (L : List (Fibre α×(List α→Rat))) :
    jointMean (L.map Prod.fst) (fibreProduct (L.map Prod.snd))=
      (L.map (fun p => takeMean p.1.bank p.1.need p.2)).prod := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.map_cons,List.prod_cons,jointMean,fibreProduct,joint_scale,ih]
    have e : (fun q => p.2 q*(L.map (fun p => takeMean p.1.bank p.1.need p.2)).prod)=
        (fun q => (L.map (fun p => takeMean p.1.bank p.1.need p.2)).prod*p.2 q) :=
      funext fun _ => Rat.mul_comm .. 
    rw [e,uniform_scale,Rat.mul_comm]

theorem joint_observes_one (P : List (Fibre α)) (f : List α→Rat) (j : Nat)
    (hi : j<P.length) :
    jointMean P (fun L => (L[j]?).elim 0 f)=takeMean P[j].bank P[j].need f := by
  induction P generalizing j with
  | nil => simp at hi
  | cons S P ih =>
    cases j with
    | zero =>
      simp only [jointMean,List.getElem?_cons_zero,Option.elim_some,joint_const,List.getElem_cons_zero]
    | succ j =>
      simp only [jointMean,List.getElem?_cons_succ,List.getElem_cons_succ,ih j (Nat.lt_of_succ_lt_succ hi),uniform_const]

theorem joint_sum {β : Type} (B : List (Fibre α)) (C : List β) (f : β→List (List α)→Rat) :
    jointMean B (fun L => (C.map (fun t => f t L)).sum)=
      (C.map (fun t => jointMean B (f t))).sum := by
  induction C with
  | nil => exact joint_const B 0
  | cons x C ih => simp only [List.map_cons,List.sum_cons,joint_add,ih]

theorem joint_choose {β : Type} (B : List (Fibre α)) (C : List β) (test : β→List (List α)→Bool)
    {q : Rat} (rare : ∀ t∈C,jointMean B (fun L => indicator (test t L))≤q)
    (few : (C.length:Rat)*q<1) :
    ∃ L,Joint B L ∧ ∀ t∈C,test t L=false := by
  let alarm (L : List (List α)) := (C.map (fun t => indicator (test t L))).sum
  have mean : jointMean B alarm≤(C.length:Rat)*q := by
    unfold alarm
    rw [joint_sum]
    have order := rat_sum_map_le C _ (fun _ => q) rare
    rwa [rat_sum_const] at order
  have pos : 0<jointMean B (fun L => 1+(-1)*alarm L) := by
    rw [joint_add,joint_const,joint_scale]
    grind
  obtain ⟨L,w,pos⟩ := joint_positive _ pos
  refine ⟨L,w,?_⟩
  intro t ht
  cases b : test t L
  · rfl
  · let q' (u : β) := indicator (test u L)
    have hit : q' t=1 := by simp [q',b,indicator]
    have non (u : β) : 0≤q' u := by unfold q' indicator; split <;> decide
    have ge (V : List β) (m : t∈V) : 1≤(V.map q').sum := by
      induction V with
      | nil => simp at m
      | cons u V ih =>
        rw [List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp m with (rfl|later)
        · rw [hit]
          have n := rat_sum_map_le V (fun _ => 0) q' (fun y _ => non y)
          simp only [rat_sum_const,Rat.mul_zero] at n
          grind
        · have p := ih later
          have r := non u
          grind
    have low : 1≤alarm L := ge C ht
    exact False.elim (by grind)

end BHPT.AtomPrep.PinSample
