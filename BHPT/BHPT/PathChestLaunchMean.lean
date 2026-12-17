module
public import BHPT.PathChestLaunchScale

@[expose] public section

/-! Keep the signed −jq/4 shift when pricing the E words. The
admissibility bounds 1.23 and 1.27 alone are too coarse for the
capacity estimate. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble EFlip Wire Engine

variable {b j q n m g t : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {D : DBook I L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook I (D.afterGraph P) t} {J : FProgram (hostOrder b) g n}

theorem tilted_price {s : EScale b j q n m t} (positive : 0<t)
    (total : (D.afterGraph P).edges.length=7*t+3*(j*q)+11*n)
    (a : Bool)
    (edge : Near (edgeDiag E.side (D.afterGraph P).edges a:Rat)
      (((D.afterGraph P).edges.length:Rat)/4) ((b:Rat)*s.z))
    (anchor : Near (anchorTotal E a:Rat) (t:Rat) s.γ)
    (long : Near (longDiag J E.side a:Rat) ((n:Rat)/4) s.ε) :
    s.central (calibrated E (targetDiag D E J) a) := by
  rw [total] at edge
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at edge
  rw [half_anchors] at anchor
  obtain ⟨u,v⟩ := edge
  obtain ⟨r,t'⟩ := anchor
  obtain ⟨w,l⟩ := long
  unfold EScale.central calibrated targetDiag
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr positive))]
  simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast,
    Rat.intCast_ofNat]
  constructor <;> grind only

theorem projected_tilt {s : EScale b j q n m t} (ok : s.Permitted)
    (total : (D.afterGraph P).edges.length=7*t+3*(j*q)+11*n)
    (live : Live L (D.afterGraph P)) (sl : ∀ i,E.side (L.left.toFun i)=false)
    (sr : ∀ i,E.side (L.right.toFun i)=true)
    {δ : Role→Rat}
    (tr : tracks L (D.afterGraph P) D.pending (afterWalls D P)
      (StageG.rate (fun _ => s.d) s.d δ) s.z)
    (anchor : ∀ a, Near (anchorTotal E a:Rat) (t:Rat) s.γ)
    (long : ∀ a, Near (longDiag J E.side a:Rat) ((n:Rat)/4) s.ε)
    (a : Bool) :
    let f := calibrated E (targetDiag D E J) a
    s.central f ∧ (123/100≤f ∧ f≤127/100) := by
  have edge := tracked_quarter E live sl sr tr ok.z0 a
  exact ⟨tilted_price ok.positive total a edge (anchor a) (long a),
    calibrated_range ok.positive total a edge (anchor a) (long a) ok.tilt⟩

end BHPT.PathCase.StageG
