module
public import BHPT.PathCaseATransfer

@[expose] public section

/-! A Stage-A protected-tape test with a frozen host bank. It uses
actual physical host labels for roots: the two copies of a paired
index are distinct, and neither is used as a variable target. -/
namespace BHPT.PathCase.RawStar
open BHPT.Coins BHPT.Nibble BHPT.TerminalMoments BHPT.SmallCore

variable {v g : Nat} (C : RawStar v g)

def bankTargets (bank : Fin v→Bool) := C.targets.attach.filter fun x => bank x.val

def bankSlab (bank : Fin v→Bool) := (C.bankTargets bank).map C.term

def bankForecast (bank : Fin v→Bool) (p : Rat) (s : Fin g→Rat) : Rat :=
  ((C.bankTargets bank).length:Rat)*(v:Rat)⁻¹*
    (p^C.centers.length*(C.flags.map fun a => prescribedWeight (s a.1) (some a.2)).prod)

theorem bank_terms_sub (bank : Fin v→Bool) : C.bankSlab bank ⊆ C.slab := by
  intro w h
  obtain ⟨z,rank,rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨z,(List.mem_filter.mp rank).1,rfl⟩

theorem bank_reads (bank : Fin v→Bool) (a : RawAddress v g) :
    ((C.bankSlab bank).filter (·.inspects a)).length≤1 := by
  have nd : (C.targets.attach).Nodup := by
    have base : (C.targets.attach.map Subtype.val).Nodup := by
      rw [List.attach_map_subtype_val]
      exact Hall.without_nodup (List.nodup_finRange v)
    exact (List.pairwise_map.mp base).imp (fun ne eq => ne (congrArg Subtype.val eq))
  rw [bankSlab,List.filter_map,List.length_map]
  apply singleton_count_by_unique _ (nd.filter _)
  intro i j _ _ hi hj
  exact C.isolated i j (TestTerm.inspects_iff.mp hi) (TestTerm.inspects_iff.mp hj)

theorem bank_length (bank : Fin v→Bool) : (C.bankSlab bank).length≤v := by
  have h := List.length_filter_le (fun (i : C.Target) => bank i.val) C.targets.attach
  simpa only [bankSlab,bankTargets,List.length_map,List.length_attach,slab] using
    Nat.le_trans h (by simpa only [List.length_attach,slab,List.length_map] using C.slab_length)

theorem bank_mean (bank : Fin v→Bool) (p : Rat) (s : Fin g→Rat) :
    expectation (rawLaw p s) (rawAddresses v g) (score (C.bankSlab bank)) =
      C.bankForecast bank p s := by
  have eq : score (C.bankSlab bank) =
      fun ω => ((C.bankTargets bank).map fun a => (C.term a).score ω).sum := by
    funext ω
    simp only [score,bankSlab,List.map_map,Function.comp_def]
  rw [eq,expectation_sum]
  rw [List.map_congr_left (fun a _ => C.term_mean p s a),rat_sum_const]
  unfold bankForecast
  rw [Rat.mul_assoc]

noncomputable def bankCount (bank : Fin v→Bool) (G : Graph v) (M : Fin g→Fin v→Bool) :=
  (List.finRange v).countP fun z => bank z && C.actualMask G M z

theorem bank_read (bank : Fin v→Bool) (ω : RawAddress v g→Bool) :
    score (C.bankSlab bank) ω = (C.bankCount bank (rawGraph ω) (rawAllowed ω):Rat)*(v:Rat)⁻¹ := by
  let Y := C.targets.attach.filter fun z => bank z.val && takes (C.bits z) ω
  have qty : Y.length=C.bankCount bank (rawGraph ω) (rawAllowed ω) := by
    rw [bankCount,List.countP_eq_length_filter]
    let Z := (List.finRange v).filter fun z => bank z && C.actualMask (rawGraph ω) (rawAllowed ω) z
    have nd : (Y.map Subtype.val).Nodup := by
      have p : (C.targets.attach.map Subtype.val).Nodup := by
        rw [List.attach_map_subtype_val]
        exact Hall.without_nodup (List.nodup_finRange v)
      exact List.pairwise_map.mpr ((List.pairwise_map.mp p).filter _)
    have e : (Y.map Subtype.val).Perm Z := by
      apply (List.perm_ext_iff_of_nodup nd ((List.nodup_finRange v).filter _)).mpr
      intro z
      change z∈Y.map Subtype.val ↔ z∈Z
      simp only [Y,Z,List.mem_map,List.mem_filter,List.mem_attach,true_and,
        List.mem_finRange,Bool.and_eq_true_iff]
      constructor
      · rintro ⟨x,⟨bx,hx⟩,rfl⟩
        exact ⟨bx,(C.actualMask_spec ..).mpr ((C.hit_iff ω x).mp hx)⟩
      · rintro ⟨bz,hz⟩
        have h := (C.actualMask_spec ..).mp hz
        have legal : z∈C.targets := Hall.mem_without.mpr
          ⟨List.mem_finRange _,fun r => (rawGraph ω).adj_irrefl z (h.1 z r)⟩
        exact ⟨⟨z,legal⟩,⟨bz,(C.hit_iff ω ⟨z,legal⟩).mpr h⟩,rfl⟩
    simpa only [List.length_map] using e.length_eq
  unfold score bankSlab
  rw [List.map_map]
  change ((C.bankTargets bank).map (fun a => (v:Rat)⁻¹*indicator (takes (C.bits a) ω))).sum = _
  rw [rat_sum_map_scale]
  unfold indicator
  rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one,bankTargets,List.filter_filter]
  simp only [Bool.and_comm (takes (C.bits _) ω)]
  change (v:Rat)⁻¹*(Y.length:Rat)=_
  rw [qty,Rat.mul_comm]

/-- One draw for a finite inventory of original physical roots and
fixed banks; independence is required within each raw summand only. -/
theorem choose_banks {ι : Type} (T : List ι) (star : ι→RawStar v g)
    (bank : ι→Fin v→Bool) (K r : Nat) (z p : Rat) (s : Fin g→Rat)
    (zp : 0<z) (pLaw : 0≤p ∧ p≤1) (sLaw : ∀ i,0≤s i ∧ s i≤1)
    (large : rawCutoff K z (1+(r:Rat))≤v) (many : T.length≤v^K)
    (ranks : ∀ i∈T,(star i).centers.length+(star i).flags.length≤r) :
    ∃ ω∈outcomes (rawAddresses v g),∀ i∈T,
      -z<((star i).bankCount (bank i) (rawGraph ω) (rawAllowed ω):Rat)*(v:Rat)⁻¹ -
        (star i).bankForecast (bank i) p s ∧
      ((star i).bankCount (bank i) (rawGraph ω) (rawAllowed ω):Rat)*(v:Rat)⁻¹ -
        (star i).bankForecast (bank i) p s<z := by
  have lc : rawCutoff K z (1+(r:Rat)*1)≤v := by simpa only [Rat.mul_one] using large
  obtain ⟨ω,hw,ha⟩ := chooseRawUnits K r 1 z zp v lc (rawAddresses v g) (rawLaw p s) T
    (fun i => (star i).bankSlab (bank i)) (allAddr_nd _ _) (rawLaw_valid p s pLaw sLaw) many
    (fun i _ => by simpa only [Nat.one_mul] using (star i).bank_length (bank i))
    (fun i hi a ha => by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ((star i).bank_terms_sub _ ha)
      exact ⟨by simp [term,Rat.div_def],((star i).bits_length x).symm ▸ ranks i hi⟩)
    (fun i _ a _ => (star i).bank_reads (bank i) a)
  exact ⟨ω,hw,fun i hi => by simpa only [bank_read,bank_mean] using ha i hi⟩

theorem bank_edit (bank : Fin v→Bool) (G H : Graph v) (M N : Fin g→Fin v→Bool)
    (r s : Nat)
    (edges : ∀ y∈C.centers,edgeIncidence y (Remove G H)+edgeIncidence y (Remove H G)≤r)
    (slots : ∀ i∈C.flags,edits (List.finRange v) (M i.1) (N i.1)≤s) :
    C.bankCount bank G M≤C.bankCount bank H N+C.centers.length*r+C.flags.length*s := by
  let T :=
    (bank,bank)::((C.centers.map (fun y => (AdjBit G y,AdjBit H y))) ++
      (C.flags.map (fun i => (vacancyBit M i,vacancyBit N i))))
  have e1 : condition (T.map Prod.fst) = fun x => bank x && C.actualMask G M x := by
    simp only [T,actualMask,List.map_cons,List.map_append,List.map_map,Function.comp_def]
    rfl
  have e2 : condition (T.map Prod.snd) = fun x => bank x && C.actualMask H N x := by
    simp only [T,actualMask,List.map_cons,List.map_append,List.map_map,Function.comp_def]
    rfl
  have bound {α : Type} (W : List α) (f : α→Nat) (n : Nat) (h : ∀ x∈W,f x≤n) :
      (W.map f).sum≤W.length*n := by
    induction W with
    | nil => simp
    | cons a W ih =>
      have p := h a (by simp)
      have z := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have d : (T.map fun t => edits (List.finRange v) t.1 t.2).sum≤
      C.centers.length*r+C.flags.length*s := by
    simp only [T,List.map_cons,List.sum_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    have a : edits (List.finRange v) bank bank=0 := by simp [edits]
    rw [a,Nat.zero_add]
    refine Nat.add_le_add (bound _ _ _ ?_) (bound _ _ _ ?_)
    · intro y hy
      exact Nat.le_trans (adjacent_edit_bound G H y _ (List.nodup_finRange _)) (edges y hy)
    · intro i hi
      exact Nat.le_trans (Nat.le_of_eq (label_prescription_edit _ _ _ i.2)) (slots i hi)
  have w := (pattern_change (List.finRange v) T).1
  rw [e1,e2] at w
  unfold bankCount
  omega

end BHPT.PathCase.RawStar
