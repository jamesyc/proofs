module
public import BHPT.AtomPathJointTilt

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Binary Coins Nibble PathCase.PTilt
variable {v g n A : Nat} {H : List (HubPlacement v g)} {δ M : Rat} {P : LoadProfile v}

namespace RosterJointBook
variable (B : RosterJointBook H n A δ M P)

/-- This is the common pre-tilt normalized physical profile, not
the profile after cutting exceptional coordinates. -/
def pathSpine (x y : Fin v) : Rat := ((B.law none).joint (x,y)+(B.law none).joint (y,x))/2

theorem path_spine_symm (x y : Fin v) : B.pathSpine y x=B.pathSpine x y := by
  simp only [pathSpine,Rat.add_comm]

theorem path_spine_common (stock : 0<P.stock) (src : Option (Fin v)) (x y : Fin v) :
    ((B.law src).joint (x,y)+(B.law src).joint (y,x))/2=B.pathSpine x y := by
  have a := (B.symm src x y).symm.trans (B.symm none x y)
  let q := ((B.law src).joint (x,y)+(B.law src).joint (y,x))/2
  have b : P.stock*q=P.stock*B.pathSpine x y := by
    simp only [q,pathSpine,Rat.div_def] at a ⊢
    grind
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_left (show P.stock*q≤P.stock*B.pathSpine x y by grind) stock)
    (Rat.le_of_mul_le_mul_left (show P.stock*B.pathSpine x y≤P.stock*q by grind) stock)

theorem path_spine_residual (x y : Fin v) : B.residual x y=P.stock*B.pathSpine x y := by
  rw [B.symm none x y]
  unfold pathSpine
  simp only [Rat.div_def]
  grind

theorem path_spine_normalized (v0 : 0<v) : avg (fun x => avg (B.pathSpine x))=1 := by
  let J := B.law none
  have nv : (v:Rat)≠0 := Rat.ne_of_gt (Rat.natCast_pos.mpr v0)
  have c (f : Fin v→Rat) (t : Rat) (a : anchorSum f=(v:Rat)*t) : avg f=t := by
    change anchorSum f/(v:Rat)=t
    rw [a,Rat.mul_comm (v:Rat) t,Rat.div_def,Rat.mul_assoc,Rat.mul_inv_cancel _ nv,Rat.mul_one]
  have row (x : Fin v) : avg (B.pathSpine x)=(J.first x+J.second x)/2 := by
    unfold pathSpine
    rw [avg_div,avg_add,c _ _ (J.row_sum x),c _ _ (J.col_sum x)]
  have e := funext row
  rw [e,avg_div,avg_add,c _ _ (J.first_sum.trans (Rat.mul_one _).symm),
    c _ _ (J.second_sum.trans (Rat.mul_one _).symm)]
  decide +kernel

def pathInput (v0 : 0<v) (m p e l : Rat) (m0 : 0<m) (l0 : 0≤l)
    (bias : Fin v→Rat) (zero : avg bias=0) : Input v :=
  ⟨v0,m,p,e,l,m0,l0,B.pathSpine,(fun a b => B.path_spine_symm b a),B.path_spine_normalized v0,bias,zero⟩

end RosterJointBook

/-- The positive working law is formed after applying the exact
signed tilt. Both book layers and the original pin laws are kept
visible; omitting exceptional coordinates does not alter P1's exact
physical ledger, whose statement concerns the signed layer. -/
structure PathJointBook (B : RosterJointBook H n A δ M P) (I : Input v) where
  law : Option (Fin v)→SignedJointLaw v
  exactLaw : ∀ s,law s=(B.law s).pathAlter I
  stock : I.spine=B.pathSpine
  entries : ∀ s x y,B.allowed s x=true→B.allowed s y=true→δ/2≤(law s).joint (x,y)
  bounds : ∀ s x y,Box ((law s).joint (x,y)) (M+δ/2)

namespace PathJointBook
variable {B : RosterJointBook H n A δ M P} {I : Input v}

def make (spine : I.spine=B.pathSpine) (L V : Rat)
    (shift : ∀ y,Box (I.shift y) (PathTiltEnvelope.shiftBound I L V))
    (tilt : ∀ x y,Box (I.tilt x y) (PathTiltEnvelope.jointBound I L V))
    (small : PathTiltEnvelope.jointBound I L V+2*PathTiltEnvelope.shiftBound I L V≤δ/2) :
    PathJointBook B I where
  law s := (B.law s).pathAlter I
  exactLaw _ := rfl
  stock := spine
  entries s x y hx hy :=
    (PathTiltEnvelope.stable_joint I (B.law s) (B.allowed s) δ M L V
      (fun a b ha hb => ⟨B.entries s a b ha hb,(B.jointSize s a b).2⟩) shift tilt small x y hx hy).1
  bounds s x y := by
    have r := (((B.jointSize s x y).add (tilt x y)).sub (shift x)).add (shift y)
    exact r.weaken (by grind)

variable (Q : PathJointBook B I)

def cutLaw (v0 : 0<v) (δ0 : 0<δ/2) (δ1 : δ/2≤1) (M1 : 1≤M+δ/2)
    (s : Option (Fin v)) : EdgeLaw v :=
  if all : ∀ y,B.allowed s y=true then
    (Q.law s).asEdgeLaw (δ/2) δ0 (fun x y => Q.entries s x y (all x) (all y))
  else (Q.law s).filledLaw (B.allowed s) v0 (δ/2) (M+δ/2) δ0
    ((Q.law s).filled_bounds (B.allowed s) (δ/2) (M+δ/2) δ1 M1
      (fun x y hx hy => ⟨Q.entries s x y hx hy,(Q.bounds s x y).2⟩))

theorem first_preserved (v0 : 0<v) (δ0 : 0<δ/2) (δ1 : δ/2≤1) (M1 : 1≤M+δ/2)
    (s : Option (Fin v)) (good : ∀ y,B.allowed s y=true) :
    (Q.cutLaw v0 δ0 δ1 M1 s).first=(B.law s).first := by
  rw [cutLaw,dite_eq_left good]
  change (Q.law s).first=(B.law s).first
  rw [Q.exactLaw]
  rfl

theorem second_stable (s : Option (Fin v))
    (shallow : ∀ y,Box (2*I.shift y) (δ/2)) (y : Fin v) (good : B.allowed s y=true) :
    δ/2≤(Q.law s).second y ∧ (Q.law s).second y≤2-δ/2 := by
  have b := B.marginals s y good
  have h := shallow y
  rw [Q.exactLaw,SignedJointLaw.path_alter_secondary]
  exact ⟨by have t := h.1; have u := b.2.2.1; grind,
         by have t := h.2; have u := b.2.2.2; grind⟩

theorem clipped_primary_l1 (v0 : 0<v) (δ0 : 0<δ/2) (δ1 : δ/2≤1) (M1 : 1≤M+δ/2)
    (x : Fin v) (small : SignedJointLaw.fillError (B.allowed (some x)) (M+δ/2)≤1/4) :
    let L := M+δ/2
    let e := SignedJointLaw.fillError (B.allowed (some x)) L
    anchorSum (fun y => ((Q.cutLaw v0 δ0 δ1 M1 (some x)).first y-B.pin.O x y).abs)≤
      (v:Rat)*(2*(e+2*e*L))+(anchorReject (B.allowed (some x)):Rat)*(3*L) := by
  let good := B.allowed (some x)
  let L := M+δ/2
  let e := SignedJointLaw.fillError good L
  have M0 : 0≤L := by grind
  have e0 : 0≤e := SignedJointLaw.fill_error_nonneg M0
  have pri : (Q.law (some x)).first=B.pin.O x := by
    rw [Q.exactLaw,SignedJointLaw.path_alter_preserves_primary,B.coherent]
  by_cases h : ∀ y,good y=true
  · have eq := (Q.first_preserved v0 δ0 δ1 M1 (some x) h).trans (B.coherent x)
    simp only [eq,Rat.sub_self,Rat.abs_zero,anchorSum,rat_sum_const,Rat.mul_zero]
    exact Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.mul_nonneg (by decide) (Rat.add_nonneg e0 (Rat.mul_nonneg (Rat.mul_nonneg (by decide) e0) M0))))
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (by decide) M0))
  · rw [←pri]
    unfold cutLaw
    rw [dite_eq_right h]
    exact ((Q.law (some x)).filled_first_distortion good v0 (δ/2) L δ0 M0
      ((Q.law (some x)).filled_bounds good (δ/2) L δ1 M1
        (fun a z ha hz => ⟨Q.entries (some x) a z ha hz,(Q.bounds (some x) a z).2⟩))
      (Q.bounds (some x)) small).2.2

theorem tilted_receipt (v0 : 0<P.stock) (mass : I.normal+I.pathMass+I.endMass=P.stock)
    (s : Option (Fin v)) (x y : Fin v) :
    I.normal*((Q.law s).joint (x,y)+(Q.law s).joint (y,x))/2+
      I.endMass+I.endpointBias x+I.endpointBias y+I.LMass*(I.shift x+I.shift y)=B.residual x y-I.pathMass := by
  have t := (B.law s).path_physical_exact I P.stock B.residual (fun a z => by rw [Q.stock]; exact B.path_spine_common v0 s a z)
    mass (fun a z => by rw [Q.stock]; exact B.path_spine_residual a z) x y
  rw [Q.exactLaw]
  simp only [Rat.div_def] at t ⊢
  grind

end PathJointBook
end BHPT.AtomPrep.PinMerge
