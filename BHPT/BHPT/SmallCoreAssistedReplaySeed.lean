module
public import BHPT.SmallCoreAssistedReplaySystem

@[expose] public section

namespace BHPT.SmallCore.Assisted

variable {T : Tree} {H A : Graph w} {old : List (Fin T.order)}
variable (P : PartialEmbedding T.graph H old)

/-- Reserve the mandatory good-single heads and the ordered bad-pair
fallback, obtaining an actual seed whose exact source-to-head records
are carried into the next guard replay. -/
theorem build_replay_seed (g₀ g₁ : Fin T.order) (different : g₀≠g₁)
    (g₀old : g₀∈old) (g₁old : g₁∈old)
    (bad : List (Test (Fin w))) (M : List (Fin T.order)) (Mn : M.Nodup) (Mo : M⊆old)
    (offers : Fin T.order→List (Fin w)) (offND : ∀ u∈M,(offers u).Nodup)
    (room : ∀ u∈M,M.length+(bad.flatMap Test.heads).length≤(offers u).length)
    (edge : ∀ u∈M,∀ y∈offers u,A.Adj (P.image u) y)
    (noOld : ∀ u∈M,∀ y∈offers u,y∉old.map P.image)
    (badOld : ∀ y∈bad.flatMap Test.heads,y∉old.map P.image)
    (badNoDup : (bad.flatMap Test.heads).Nodup)
    (safe : ∀ s∈bad,match s with
      | .single y => A.Adj (P.image g₀) y ∨ A.Adj (P.image g₁) y
      | .pair y z => A.Adj (P.image g₀) y ∧ A.Adj (P.image g₁) z)
    (cap : Fin T.order→Nat)
    (supply : ∀ u,(if u=g₀ ∨ u=g₁ then bad.length else 0)+(if u∈M then 1 else 0)≤
      (siteTickets T old cap u).length) :
    ∃ seed : List (Payment T w),∃ forced : List (Fin T.order×Fin w),
      forced.map Prod.fst=M ∧
      seed.map (fun r => (r.1.1,r.2))=forced++bad.flatMap (badTarget (A:=A) P g₀ g₁) ∧
      seed.map Prod.snd=forced.map Prod.snd++bad.flatMap Test.heads ∧
      (seed.map Prod.snd).Nodup ∧ (seed.map Prod.fst).Nodup ∧
      (∀ r∈seed,r.1∈siteTickets T old cap r.1.1 ∧ legalSpoke (A:=A) P r) ∧
      (∀ r∈forced,r.2∈offers r.1) ∧
      M.map P.image⊆seed.map (fun r => P.image r.1.1) := by
  let B := bad.flatMap (badTarget (A:=A) P g₀ g₁)
  obtain ⟨D,dOwners,dNo,dLegal⟩ :=
    force_centers P M offers offND (bad.flatMap Test.heads) badNoDup room edge
  have bLegal (p : Fin T.order×Fin w) (pm : p∈B) :
      (p.1=g₀ ∨ p.1=g₁) ∧ A.Adj (P.image p.1) p.2 := by
    obtain ⟨s,sm,hm⟩ := List.mem_flatMap.mp pm
    exact bad_target_each P g₀ g₁ s (safe s sm) p hm
  have slots (u : Fin T.order) :
      usage (D++B) u+usage ([] : List (Fin T.order×Fin T.order)) u≤
        (siteTickets T old cap u).length := by
    have dl : usage D u≤if u∈M then 1 else 0 := by
      by_cases h : u∈M
      · rw [ite_eq_left h]; exact usage_ones D (dOwners.symm ▸ Mn) u
      · rw [ite_eq_right h]
        exact Nat.le_of_eq (zero_usage D u (fun a hm eq => h
          (dOwners ▸ List.mem_map.mpr ⟨a,hm,eq⟩)))
    have bl : usage B u≤if u=g₀ ∨ u=g₁ then bad.length else 0 := by
      by_cases h : u=g₀ ∨ u=g₁
      · rw [ite_eq_left h]
        exact bad_target_usage P g₀ g₁ different bad u
      · rw [ite_eq_right h]
        exact Nat.le_of_eq (zero_usage B u (fun a hm eq => h (eq ▸ (bLegal a hm).1)))
    change usage (D++B) u+0≤_
    rw [usage_add,Nat.add_zero]
    exact Nat.le_trans (Nat.add_le_add dl bl) (Nat.add_comm _ _ ▸ supply u)
  obtain ⟨S,literal,stockND,ticket⟩ := choose_seed_tickets (T:=T) (old:=old) cap (D++B) []
    List.nodup_nil slots
  have hHead : S.map Prod.snd=D.map Prod.snd++bad.flatMap Test.heads := by
    have res := congrArg (List.map Prod.snd) literal
    simpa [B,List.map_map,Function.comp_def,bad_target_heads] using res
  refine ⟨S,D,dOwners,literal,hHead,hHead.symm ▸ dNo,by simpa using stockND,?_,
    fun a am => (dLegal a am).1,?_⟩
  · intro a am
    have real := ticket a am
    have rt := site_ticket_spec real
    have m : (a.1.1,a.2)∈D++B := literal ▸ List.mem_map.mpr ⟨a,am,rfl⟩
    refine ⟨real,?_,rt.2.1,rt.2.2,?_,?_⟩
    rcases List.mem_append.mp m with mm|mm
    · exact Mo (dOwners ▸ List.mem_map.mpr ⟨_,mm,rfl⟩)
    · exact (bLegal _ mm).1.elim (fun e => e.symm ▸ g₀old) (fun e => e.symm ▸ g₁old)
    rcases List.mem_append.mp m with mm|mm
    · exact noOld _ (dOwners ▸ List.mem_map.mpr ⟨_,mm,rfl⟩) _ (dLegal _ mm).1
    · exact badOld _ ((bad_target_heads (A:=A) P g₀ g₁ bad) ▸ List.mem_map.mpr ⟨_,mm,rfl⟩)
    rcases List.mem_append.mp m with mm|mm
    · exact (dLegal _ mm).2
    · exact (bLegal _ mm).2
  · intro p pm
    obtain ⟨u,um,e⟩ := List.mem_map.mp pm
    obtain ⟨a,am,atU⟩ := List.mem_map.mp (dOwners.symm ▸ um)
    obtain ⟨s,sm,k⟩ := List.mem_map.mp (literal.symm ▸ List.mem_append_left B am)
    exact List.mem_map.mpr ⟨s,sm,(congrArg P.image ((congrArg Prod.fst k).trans atU)).trans e⟩

end BHPT.SmallCore.Assisted
