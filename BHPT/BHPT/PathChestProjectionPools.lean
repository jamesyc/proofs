module
public import BHPT.PathChestProbeSweptObserved
public import BHPT.PathCaseMenuFreeze

@[expose] public section

/-! Actual Stage E candidate projections need arbitrary (up to two)
distinct physical roots, including opposite-bank roots of the same
paired index. Their masks are the original J2 guest masks, not the
J0 masks in the terminal word catalogue. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.SmallCore BHPT.Coins BHPT.Nibble Wire PathEnumeration

variable {v g j : Nat}

def roleGate (free : Fin g→Fin v→Bool) (colour : Fin v→Bool)
    (a : Fin g) (s : Bool) (x : Fin v) :=
  free a x && (colour x == s)

noncomputable def projectedPools (S : Fin j→AtomTemplate v g)
    (G : Graph v) (free : Fin g→Fin v→Bool) (colour : Fin v→Bool) :=
  (List.finRange g).flatMap fun a =>
    (positions v).flatMap fun Y =>
      [menu S G (roleGate free colour a false) Y,menu S G (roleGate free colour a true) Y]

theorem mem_projectedPools (S : Fin j→AtomTemplate v g)
    (G : Graph v) (free : Fin g→Fin v→Bool) (colour : Fin v→Bool)
    (a : Fin g) (s : Bool) (Y : List (Fin v)) (nd : Y.Nodup) (le : Y.length≤2) :
    menu S G (roleGate free colour a s) Y∈projectedPools S G free colour := by
  exact List.mem_flatMap.mpr ⟨a,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨Y,(position_mem _).mpr ⟨nd,le⟩,by cases s <;> simp⟩⟩

theorem projectedPools_bound (S : Fin j→AtomTemplate v g)
    (G : Graph v) (free : Fin g→Fin v→Bool) (colour : Fin v→Bool) :
    ∀ W∈projectedPools S G free colour,W.Bound 8 := by
  intro W h
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨Y,adm,h⟩ := List.mem_flatMap.mp h
  obtain ⟨nd,len⟩ := (position_mem _).mp adm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> apply menu_bound G _ nd (by omega) (by decide)

theorem projectedPools_size (S : Fin j→AtomTemplate v g)
    (G : Graph v) (free : Fin g→Fin v→Bool) (colour : Fin v→Bool)
    (v0 : 16≤v) (small : g≤2*v) :
    (projectedPools S G free colour).length≤v^6 := by
  rw [projectedPools,ShortWords.flat_length _ _ ((positions v).length*2)
    (fun _ _ => ShortWords.flat_length _ _ 2 (fun _ _ => rfl)),List.length_finRange]
  have p : (positions v).length ≤ (v+1)^2 := by
    exact Nat.le_trans (List.length_filter_le _ _) (by
      simpa only [List.length_finRange] using ShortWords.cardinal (List.finRange v) 2)
  have sq : 16*v≤v^2 := by rw [Nat.pow_two];exact Nat.mul_le_mul_right _ v0
  have f1 : g*2≤v^2 := by omega
  have a : v+1≤v^2 := by omega
  have m : g*((positions v).length*2)=(g*2)*(positions v).length := by ac_rfl
  rw [m]
  refine Nat.le_trans (Nat.mul_le_mul f1 (Nat.le_trans p (Nat.pow_le_pow_left a 2))) ?_
  rw [←Nat.pow_mul,←Nat.pow_add]
  exact Nat.le_refl _

section ActualD
variable {b m j₀ q : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {D : DBook I L G j₀ q}

/-- The same D draw that pays exact paths and proves the D census
also observes all future E projected extension pools. The observer
list does not depend on the later repaired E word choices. -/
theorem pay_gridD_E_pools {l u : Nat} (J : FProgram (hostOrder b) l u) {f : Literal b j₀ → Rat} {δ : Engine.Role→Rat} {z z₀ Δ : Rat}
    (free : Fin m→Fin (hostOrder b)→Bool) (colour : Fin (hostOrder b)→Bool)
    (plan : MenuPlan D.roster.templates 8 18 Δ)
    (p : DForecast D (remain plan.T plan.w) f δ z₀ z Δ)
    (v0 : 16≤hostOrder b) (j0 : j₀≤hostOrder b) (m0 : m≤2*hostOrder b) (l0 : l≤hostOrder b) :
    ∃ P : PaidOrdinaryAtoms D.roster.templates, P.choices⊆plan.T ∧
      tracks L (D.afterGraph P) D.pending (afterWalls D P) f z₀ ∧
      Census L D.pending (afterWalls D P) δ z ∧
      (∀ W∈frequencyTests D.roster.templates J colour G,
        Read W P (remain plan.T plan.w) Δ) ∧
      ∀ a s (Y : List (Fin (hostOrder b))), Y.Nodup → Y.length≤2 →
        Read (menu D.roster.templates G (roleGate free colour a s) Y) P
          (remain plan.T plan.w) Δ := by
  let v := hostOrder b
  let T := frequencyTests D.roster.templates J colour G ++
    projectedPools D.roster.templates G free colour
  have bound : ∀ W∈T,W.Bound 8 := by
    intro W h
    rcases List.mem_append.mp h with p | q
    · exact frequency_bound _ _ _ _ (by decide) _ p
    · exact projectedPools_bound _ _ _ _ _ q
  have sz : (frequencyTests D.roster.templates J colour G).length≤v^6 := by
    have sq : 16*v≤v^2 := by rw [Nat.pow_two];exact Nat.mul_le_mul_right _ v0
    have f1 : l*2+v*2≤v^2 := by dsimp [v] at *; omega
    have a : v+1≤v^2 := by dsimp [v] at *; omega
    have w := Nat.mul_le_mul f1 (Nat.pow_le_pow_left a 2)
    rw [←Nat.pow_mul,←Nat.pow_add] at w
    exact Nat.le_trans (frequency_size ..) w
  have many : T.length≤v^17 := by
    rw [List.length_append]
    have a := Nat.add_le_add sz (projectedPools_size D.roster.templates G free colour v0 m0)
    have p := Nat.mul_le_mul_left (v^6) (show 2≤v by dsimp [v]; omega)
    rw [Nat.mul_two,←Nat.pow_succ] at p
    exact Nat.le_trans a (Nat.le_trans p (Nat.pow_le_pow_right (by dsimp [v]; omega) (by decide)))
  obtain ⟨P,legal,tr,rows,rd⟩ := pay_gridD_with plan p v0 j0 (by decide)
    (by decide) T bound many
  refine ⟨P,legal,tr,rows,fun W h => rd W (List.mem_append.mpr (.inl h)),?_⟩
  intro a s Y nd len
  exact rd _ (List.mem_append.mpr (.inr (mem_projectedPools _ _ _ _ a s Y nd len)))

end ActualD

section ActualE
variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

theorem projected_pool (a : Fin t) (i : Fin 6) (Y : List (Fin (hostOrder b))) :
    common G ((E.roster.job a).pool (Piece.inside i)) Y =
      PathMenu.eligible G (k:=0)
        (fun _ => roleGate E.free E.side (E.origin a).1
          ((E.word a).bit (Piece.inside i))) 0 Y := by
  unfold common PathMenu.eligible
  -- Both sides are the same filtered finRange, not just equipotent.
  rw [show (E.roster.job a).pool (Piece.inside i) =
    (List.finRange (hostOrder b)).filter (roleGate E.free E.side (E.origin a).1
      ((E.word a).bit (Piece.inside i))) from by
        let Q : Piece G m 6 := E.roster.job a
        change Q.pool (Piece.inside i) = _
        unfold Piece.pool Piece.inside
        have h0 : i.val+1≠0 := by omega
        have h7 : i.val+1≠6+1 := by have z := i.isLt; omega
        rw [dite_eq_right h0,dite_eq_right h7]
        apply List.filter_congr
        intro x _
        have z : (⟨i.val+1-1+1,by have := i.isLt; omega⟩:Fin 8)=⟨i.val+1,by have := i.isLt; omega⟩ := Fin.ext (by change i.val+1-1+1=i.val+1; omega)
        change (E.free (E.origin a).1 x && (E.side x == (E.word a).bit _)) = _
        rw [z]
        rfl]
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  rw [Bool.and_comm]

/-- A concrete pricing input for an E interior role on the actual
repaired D remainder, not a new draw or an abstract count. -/
theorem projected_pool_read
    {G₀ : Graph (hostOrder b)} {n : Nat} {S : Fin n→AtomTemplate (hostOrder b) m}
    (P : PaidOrdinaryAtoms S) {q : BulkSite (hostOrder b) m n→Rat} {Δ : Rat}
    (post : G=GraphRemainder G₀ (P.choices.flatMap AtomChoice.edges))
    (a : Fin t) (i : Fin 6) (Y : List (Fin (hostOrder b)))
    (read : Read (menu S G₀ (roleGate E.free E.side (E.origin a).1
      ((E.word a).bit (Piece.inside i))) Y) P q Δ) :
    Box (((common G ((E.roster.job a).pool (Piece.inside i)) Y).length:Rat) -
      (menu S G₀ (roleGate E.free E.side (E.origin a).1
        ((E.word a).bit (Piece.inside i))) Y).score q) (Δ*(hostOrder b:Rat)) := by
  have obs := read_menu P G₀ _ Y read
  rw [←post,← projected_pool E a i Y] at obs
  exact obs

end ActualE
end BHPT.PathCase.StageG
