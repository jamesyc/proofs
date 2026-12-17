module
public import BHPT.AtomCandidateEnumeration
public import BHPT.AtomPayment

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble Binary
variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

/-- The load of a true native resource under one finite backup law.
Repeated candidate labels are allowed, and their masses are summed. -/
def backupResourceLoad {m : Nat} (G : Hypergraph v m) (L : List (Fin m))
    (w : Fin m→Rat) (r : Fin v) : Rat :=
  (L.map fun f => if r∈G.support f then w f else 0).sum

def forbiddenBackup {m : Nat} (G : Hypergraph v m) (B : List (Fin v)) (f : Fin m) : Prop :=
  ∃ x∈B,x∈G.support f

noncomputable def blockedBackupMass {m : Nat} (G : Hypergraph v m) (B : List (Fin v))
    (L : List (Fin m)) (w : Fin m→Rat) : Rat := by
  classical
  exact (L.map fun f => if forbiddenBackup G B f then w f else 0).sum

/-- Deterministic union bound on weights of exact candidates. It
does not posit independence among an atom's different slots or
edges, and the blocking list can itself come from earlier choices. -/
theorem blocked_backup_mass_le {m : Nat} (G : Hypergraph v m) (B : List (Fin v))
    (L : List (Fin m)) (w : Fin m→Rat) (pos : ∀ f∈L,0≤w f) :
    blockedBackupMass G B L w≤(B.map (backupResourceLoad G L w)).sum := by
  classical
  unfold blockedBackupMass backupResourceLoad
  let u := fun (r : Fin v) (f : Fin m) => if r∈G.support f then w f else 0
  have e : (B.map (fun r => (L.map (fun f => if r∈G.support f then w f else 0)).sum)).sum=
      (L.map (fun f => (B.map (fun r => if r∈G.support f then w f else 0)).sum)).sum :=
    rat_sum_map_swap B L u
  rw [e]
  apply rat_sum_map_le
  intro f hf
  have n0 (x : Fin v) (hx : x∈B) : 0≤(if x∈G.support f then w f else 0) := by
    split <;> first | exact pos f hf | exact Rat.le_refl
  by_cases hit : forbiddenBackup G B f
  · rw [ite_eq_left hit]
    obtain ⟨b,hb,h⟩ := hit
    have r := one_mem_le_sum B _ n0 hb
    simpa only [ite_eq_left h] using r
  · rw [ite_eq_right hit]
    exact sum_nonneg B _ n0

theorem choose_unblocked_backup {m : Nat} (G : Hypergraph v m) (B : List (Fin v))
    (L : List (Fin m)) (w : Fin m→Rat) (pos : ∀ f∈L,0≤w f)
    (total : (L.map w).sum=1) (room : (B.map (backupResourceLoad G L w)).sum<1) :
    ∃ k∈L,∀ a∈G.support k,a∉B := by
  classical
  apply Classical.byContradiction
  intro h
  have hit (f : Fin m) (hf : f∈L) : forbiddenBackup G B f := by
    apply Classical.byContradiction
    intro nh
    exact h ⟨f,hf,fun a ha hb => nh ⟨a,hb,ha⟩⟩
  have e : blockedBackupMass G B L w=1 := by
    unfold blockedBackupMass
    rw [List.map_congr_left (fun f hf => ite_eq_left (hit f hf)),total]
  have q := blocked_backup_mass_le G B L w pos
  rw [e] at q
  grind

theorem sum_backup_bounds {m : Nat} (G : Hypergraph v m) (L : List (Fin m))
    (w : Fin m→Rat) (B : List (Fin v)) (envelope : Rat)
    (h : ∀ x∈B,backupResourceLoad G L w x≤envelope) :
    (B.map (backupResourceLoad G L w)).sum≤(B.length:Rat)*envelope := by
  simpa only [rat_sum_const] using (rat_sum_map_le B _ _ h)

theorem choose_backup_from_four_ledgers {m : Nat} (G : Hypergraph v m) (L : List (Fin m))
    (w : Fin m→Rat) (pos : ∀ f∈L,0≤w f) (total : (L.map w).sum=1)
    (sat usedSlot anchored usedOther : List (Fin v))
    (p q : Rat)
    (one₁ : ∀ r∈sat,backupResourceLoad G L w r≤p)
    (one₂ : ∀ r∈usedSlot,backupResourceLoad G L w r≤p)
    (one₃ : ∀ r∈anchored,backupResourceLoad G L w r≤p)
    (two : ∀ r∈usedOther,backupResourceLoad G L w r≤q)
    (room : (sat.length:Rat)*p+(usedSlot.length:Rat)*p+(anchored.length:Rat)*p+
      (usedOther.length:Rat)*q<1) :
    ∃ f∈L,∀ r∈G.support f,r∉((sat++usedSlot)++anchored)++usedOther := by
  apply choose_unblocked_backup G _ L w pos total
  simp only [List.map_append,List.sum_append]
  have k := rat_add_le (rat_add_le (rat_add_le (sum_backup_bounds G L w sat p one₁)
      (sum_backup_bounds G L w usedSlot p one₂)) (sum_backup_bounds G L w anchored p one₃))
      (sum_backup_bounds G L w usedOther q two)
  grind

end BHPT.AtomPrep
