module
public import BHPT.SmallCoreAssistedPrep

@[expose] public section

namespace BHPT.SmallCore.Assisted

theorem remove_used_perm {α : Type} [DecidableEq α] {L D : List α}
    (ld : L.Nodup) (dd : D.Nodup) (sub : D⊆L) : (D++mask L D).Perm L := by
  have disjoint : (D++mask L D).Nodup := List.nodup_append.mpr
    ⟨dd,ld.filter _,fun a am b bm eq => (mem_mask.mp bm).2 (eq ▸ am)⟩
  apply (List.perm_ext_iff_of_nodup disjoint ld).mpr
  intro x
  rw [List.mem_append,mem_mask]
  constructor
  · exact fun h => h.elim (fun z => sub z) And.left
  · intro h
    by_cases inD : x∈D
    · exact .inl inD
    · exact .inr ⟨h,inD⟩

theorem only_head (L : List α) : (L.map Test.single).flatMap Test.heads=L := by
  induction L with
  | nil => rfl
  | cons a D ih =>
    simp [Test.heads,ih]

variable {T : Tree} {H A : Graph w} {old : List (Fin T.order)}
variable (P : PartialEmbedding T.graph H old)

open Classical in
/-- Carry out the entire deterministic §3.2 payment after the center
placement, from the original tips and the paper's good-test capacities.
The optional outside site is one of the mandatory centers. -/
theorem pay_assisted
    (g₀ g₁ : Fin T.order) (different : g₀≠g₁) (g₀old : g₀∈old) (g₁old : g₁∈old)
    (bad : List (Test (Fin w))) (single : List (Fin w)) (paired : List (Test (Fin w)))
    (C : List (Fin T.order)) (Cnd : C.Nodup) (Csub : C⊆old)
    (centers : List (Fin T.order)) (centerND : centers.Nodup) (centerOld : centers⊆old)
    (offer : Fin T.order→List (Fin w))
    (offND : ∀ u∈C,(offer u).Nodup) (offSub : ∀ u∈C,offer u⊆single)
    (room : ∀ u∈C,C.length+(bad.flatMap Test.heads).length≤(offer u).length)
    (edge : ∀ u∈C,∀ y∈offer u,A.Adj (P.image u) y)
    (noOld : ∀ y∈(bad.flatMap Test.heads++single)++paired.flatMap Test.heads,
      y∉old.map P.image)
    (distinctHeads : ((bad.flatMap Test.heads++single)++paired.flatMap Test.heads).Nodup)
    (q : Nat) (qroom : ((bad.flatMap Test.heads++single)++paired.flatMap Test.heads).length≤q)
    (cover : List (Fin w))
    (coverSpec : cover⊆((bad.flatMap Test.heads++single)++paired.flatMap Test.heads)++C.map P.image)
    (safe : ∀ s∈bad,match s with
      | .single y => A.Adj (P.image g₀) y ∨ A.Adj (P.image g₁) y
      | .pair y z => A.Adj (P.image g₀) y ∧ A.Adj (P.image g₁) z)
    (cap : Fin T.order→Nat)
    (seedStock : ∀ u,(if u=g₀ ∨ u=g₁ then bad.length else 0)+(if u∈C then 1 else 0)≤
      (siteTickets T old cap u).length)
    (supply : ∀ u∈centers,cap u≤(freeTips T old u).length)
    (oneCap : ∀ u,cap u≤q/1000)
    (rich : ∀ s∈single.map Test.single++paired,3*q≤mass centers
      (fun u => if (∀ y∈s.heads,A.Adj (P.image u) y) then cap u else 0))
    (included : A.edges⊆H.edges) :
    ∃ added : List (Fin T.order),∃ Q : PartialEmbedding T.graph H (old++added),∃ E : List (Edge w),
      E.Nodup ∧ E⊆A.edges ∧ E.length≤q ∧ (∀ x∈cover,∃ e∈E,endpoint e x) ∧
      (∀ u∈old,Q.image u=P.image u) := by
  let B := bad.flatMap Test.heads
  let G := paired.flatMap Test.heads
  let heads := (B++single)++G
  have badND : B.Nodup := (List.nodup_append.mp (List.nodup_append.mp distinctHeads).1).1
  have Snd : single.Nodup := (List.nodup_append.mp (List.nodup_append.mp distinctHeads).1).2.1
  obtain ⟨seed,Fd,fOwners,fHeads,ndH,ndT,seedOK,actual,span⟩ :=
    prepare_seed P g₀ g₁ different g₀old g₁old bad C Cnd Csub offer offND room edge
      (fun u um y ym => noOld y (List.mem_append_left _ (List.mem_append_right _ (offSub u um ym))))
      (fun y ym => noOld y (List.mem_append_left _ (List.mem_append_left _ ym))) badND safe cap seedStock
  let used := Fd.map Prod.snd
  let unused := mask single used
  let todo := unused.map Test.single++paired
  have fSub : used⊆single := by
    intro y ym
    obtain ⟨u,uo,rfl⟩ := List.mem_map.mp ym
    have m : u.1∈C := fOwners ▸ List.mem_map.mpr ⟨u,uo,rfl⟩
    exact offSub u.1 m (actual u uo)
  have fnd : used.Nodup := by
    rw [fHeads] at ndH
    exact (List.nodup_append.mp ndH).1
  have permU := remove_used_perm Snd fnd fSub
  have todoHeads : todo.flatMap Test.heads=unused++G := by
    simp [todo,G,only_head]
  have hPerm : (seed.map Prod.snd++todo.flatMap Test.heads).Perm heads := by
    rw [fHeads,todoHeads]
    have rearrange := (List.perm_append_comm (l₁:=used) (l₂:=B)).append_right (unused++G)
    have rhs := (permU.append_left B).append_right G
    exact rearrange.trans (by simpa only [heads,List.append_assoc] using rhs)
  have ndAll := hPerm.nodup_iff.mpr distinctHeads
  have capAll := hPerm.length_eq
  rw [List.length_append,List.length_map] at capAll
  have roomAll : seed.length+(todo.flatMap Test.heads).length≤q := by
    change heads.length≤q at qroom
    omega
  have todoSub : todo⊆single.map Test.single++paired := by
    intro s sm
    rcases List.mem_append.mp sm with ts|ps
    · obtain ⟨y,ym,rfl⟩ := List.mem_map.mp ts
      exact List.mem_append_left _ (List.mem_map.mpr ⟨y,(mem_mask.mp ym).1,rfl⟩)
    · exact List.mem_append_right _ ps
  have fresh : ∀ y∈todo.flatMap Test.heads,y∉old.map P.image := by
    intro y ym
    exact noOld y (hPerm.mem_iff.mp (List.mem_append_right _ ym))
  have finalCover : cover⊆(seed.map Prod.snd++todo.flatMap Test.heads)++
      seed.map (fun r => P.image r.1.1) := by
    intro y ym
    rcases List.mem_append.mp (coverSpec ym) with inH|inC
    · exact List.mem_append_left _ (hPerm.mem_iff.mpr inH)
    · exact List.mem_append_right _ (span inC)
  obtain ⟨E,_,Q,paid,nd,sub,count,hits,same,_⟩ :=
    pay_system P centers cap seed todo q cover centerND centerOld supply oneCap seedOK ndT
      roomAll ndAll fresh (fun s sm => rich s (todoSub sm)) finalCover included
  exact ⟨_,Q,paid,nd,sub,count,hits,same⟩

end BHPT.SmallCore.Assisted
