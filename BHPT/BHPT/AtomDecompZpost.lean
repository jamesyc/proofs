module
public import BHPT.AtomDecompZmean

@[expose] public section

/-! The conditional price at a named original port only needs
certificates for entries actually posted there. Swapping the finite
sums keeps multiplicities, including repeated ancestors. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open Coins Nibble Binary PinMerge
variable {g v c K t N : Nat} {F : Family g} {U D : AtomDecomposition F K}
    {L : Fin g→Nat} (R : D.Expansion)
    (label : (i : Fin g)→Fin (F i).order→Fin v) (s : Fin g→Fin v→Bool) (e : Edge v→Bool)
    {H : List (HubPlacement v g)} {P : BulkPaint v g c}
    {A : BulkHubOffer P H} (M : BulkSelection A) (h : {h // h∈H})

theorem mean_post (i u p) (f : Fin D.jobs.length→Fin (F i).order→Fin v→Rat) (z) :
    M.mean h (fun y => R.post i u p (fun a r => f a r y) z) =
      R.post i u p (fun a r => M.mean h (f a r)) z := by
  simp only [R.post_at,M.mean_sum,M.mean_gate]

theorem mean_sitePost (i u p) (f : R.SiteArray label s e i) (z) :
    M.mean h (R.sitePost label s e i u p f z) =
      R.post i u p (fun a r => (R.table label s e a).siteSum
        (fun x => M.mean h (f a x r))) z := by
  unfold sitePost
  rw [R.mean_post M h i u p (R.period label s e i f)]
  apply R.post_diag
  intro a _
  exact M.mean_sum h (List.finRange _) (fun x => f a x z)

theorem read_sitePost (cost : D.Costed t N L) (dom : D.Recrop U)
    (i u p) (f : R.SiteArray label s e i) (z) (ε : Rat) (pos : 0≤ε)
    (cap : ∀ a∈D.atGuest i,z∈R.roster i u p a → ∀ x,
      Box (M.mean h (f a x z)) (((R.table label s e a).siteWeight x:Rat)*ε)) :
    Box (M.mean h (R.sitePost label s e i u p f z)) ((U.fixedTest i p z:Rat)*ε) := by
  rw [R.mean_sitePost label s e M h]
  let k := fun (a : Fin D.jobs.length) (r : Fin (F i).order) =>
    if z=r then (R.table label s e a).siteSum (fun x => M.mean h (f a x z)) else 0
  rw [R.post_diag i u p _ k z (fun a _ => (ite_eq_left (Eq.refl z)).symm)]
  apply dom.post_one cost R i u p k (fun a => (R.table label s e a).rowWeight)
    (fun _ a => D.allowance_actual R label s e a) ε pos
  intro a hit r has
  unfold k
  split
  next eq =>
    subst r
    exact (R.table label s e a).site_bound _ _ (cap a hit has)
  next =>
    have q := Rat.mul_nonneg (Rat.natCast_nonneg (a := (R.table label s e a).rowWeight)) pos
    exact ⟨by grind,q⟩

end BHPT.AtomPrep.AtomDecomposition.Expansion
