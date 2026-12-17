module
public import BHPT.SmallCoreAssistedLargePanelPeak
public import BHPT.SmallCoreAssistedClosedBook

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner ExceptionalSelected

/-- The outside label is also the immutable original guest ID. Every
job retains its full original source, not a replacement rooted tree. -/
structure LargeGuest (F : Fin w→Tree) (p K n b q z : Nat) where
  id : Fin w
  guards : Fin w×Fin w
  eligible : EligibleSource (F id) n b K q
  source : LargeAssistedSource eligible p z

namespace LargeGuest
variable {F : Fin w→Tree} {p K n b q z : Nat}

def guardJob (g : LargeGuest F p K n b q z) : ClosedGuest F p K n b :=
  ⟨g.id,g.source.main,g.guards⟩

abbrev waiting (L : List (LargeGuest F p K n b q z)) :=
  ClosedGuest.waitingBill (L.map guardJob)

abbrev pairs (L : List (LargeGuest F p K n b q z)) := L.map guards

theorem waiting_mass (L : List (LargeGuest F p K n b q z)) :
    mass (waiting L) Prod.snd≤L.length*(3000000*p) := by
  simpa only [List.length_map] using ClosedGuest.waiting_bill_mass (L.map guardJob)

theorem waiting_peak (L : List (LargeGuest F p K n b q z)) (nd : (pairHeads (pairs L)).Nodup)
    (x : Fin w) : forestLoad (waiting L) x≤p := by
  apply ClosedGuest.waiting_bill_peak
  simpa only [List.map_map,Function.comp_def,guardJob] using nd

def centerBill (g : LargeGuest F p K n b q z) {H : Graph w}
    (f : PartialEmbedding (F g.id).graph H (finalLive g.source.fixed g.source.steps)) :=
  g.source.main.centers.map (fun u => (f.image u,tipCount (F g.id) u))

theorem book_expand (g : LargeGuest F p K n b q z) {H : Graph w}
    (f : PartialEmbedding (F g.id).graph H (finalLive g.source.fixed g.source.steps))
    (at₀ : f.image g.source.main.g₀=g.guards.1) (at₁ : f.image g.source.main.g₁=g.guards.2) :
    g.source.weightBill f=g.guardJob.guardBill++g.centerBill f := by
  simp [LargeAssistedSource.weightBill,ClosedGuest.guardBill,guardJob,centerBill,at₀,at₁]

/-- The guard bookings have been charged since the beginning. In a
large job only the selected actual new centers increase that book,
including in the exact strict admission rule. -/
theorem replace_guard_book (g : LargeGuest F p K n b q z) {H : Graph w}
    (f : PartialEmbedding (F g.id).graph H (finalLive g.source.fixed g.source.steps))
    (at₀ : f.image g.source.main.g₀=g.guards.1) (at₁ : f.image g.source.main.g₁=g.guards.2)
    (paid : List (Fin w×Nat)) (rest : List (LargeGuest F p K n b q z))
    (oldPeak : ∀ x,forestLoad (paid++waiting (g::rest)) x≤(10^10+1)*p)
    (eligible : ∀ u∈g.source.main.centers,
      forestLoad (paid++waiting (g::rest)) (f.image u)<10^10*p) :
    ∀ x,forestLoad ((paid++g.source.weightBill f)++waiting rest) x≤(10^10+1)*p := by
  intro x
  let B := paid++waiting (g::rest)
  have wr : forestLoad ((paid++g.source.weightBill f)++waiting rest) x=
        forestLoad B x+forestLoad (g.centerBill f) x := by
    unfold forestLoad B
    rw [g.book_expand f at₀ at₁,show waiting (g::rest)=g.guardJob.guardBill++waiting rest from rfl]
    simp only [mass_append_exact]
    omega
  rw [wr]
  have h := oldPeak x
  by_cases existsCenter : ∃ u∈g.source.main.centers,f.image u=x
  · obtain ⟨u,um,ux⟩ := existsCenter
    have lo := eligible u um
    rw [ux] at lo
    have z : forestLoad (g.source.weightBill f) x=tipCount (F g.id) u := by
      let D := g.source.main.g₀::g.source.main.g₁::g.source.main.centers
      have live (i : Fin (F g.id).order) (hi : i∈D) : i∈finalLive g.source.fixed g.source.steps :=
        g.source.core_bundle_live i (List.mem_cons_of_mem _ hi)
      have uh : u∈D := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ um)
      have only : (D.filter (fun i => decide (f.image i=x))).Perm [u] := by
        apply (List.perm_ext_iff_of_nodup (g.source.main.sites_nodup.filter _) (by simp)).mpr
        intro i
        rw [List.mem_filter]
        constructor
        · rintro ⟨hi,hx⟩
          exact List.mem_singleton.mpr (f.injectiveOn (live i hi) (live u uh) ((of_decide_eq_true hx).trans ux.symm))
        · intro hi
          have eq := List.eq_of_mem_singleton hi
          subst i
          exact ⟨uh,decide_eq_true ux⟩
      have sum := (only.map (tipCount (F g.id))).sum_nat
      rw [DegreeLedger.sum_filter_as_weight] at sum
      change ((g.source.weightBill f).map (fun row => if row.1=x then row.2 else 0)).sum=_
      unfold LargeAssistedSource.weightBill
      rw [List.map_map]
      simpa only [Function.comp_def,decide_eq_true_eq,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,Nat.add_zero,D] using sum
    rw [g.book_expand f at₀ at₁] at z
    unfold forestLoad at z
    rw [mass_append_exact] at z
    have cap := (g.source.main.threshold u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ um))).2.1
    change forestLoad B x<10^10*p at lo
    change forestLoad g.guardJob.guardBill x+forestLoad (g.centerBill f) x=tipCount (F g.id) u at z
    omega
  · have h₀ : forestLoad (g.centerBill f) x=0 := by
      unfold forestLoad centerBill mass
      rw [List.map_map,show ((fun row : Fin w×Nat => if row.1=x then row.2 else 0) ∘
          (fun u => (f.image u,tipCount (F g.id) u)))=(fun u => if f.image u=x then tipCount (F g.id) u else 0) from rfl]
      rw [List.map_congr_left (g:=fun _ => 0) (fun u um => by
        have no : f.image u≠x := fun h => existsCenter ⟨u,um,h⟩
        simp only [ite_eq_right no])]
      simpa [mass] using (mass_const g.source.main.centers 0)
    simpa [h₀,B] using h

end LargeGuest
end BHPT.SmallCore.Assisted
