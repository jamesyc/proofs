module
public import BHPT.SmallCoreHall

@[expose] public section

/-! Finite kernel list coloring, the terminal implication in Galvin's
edge-copy argument. A color can disappear at a vertex only if an
actual outgoing neighbor is removed with that color. -/
namespace BHPT.SmallCore.KernelColor

variable {α β : Type}

noncomputable def out (arc : α→α→Prop) (A : List α) (x : α) : List α := by
  classical
  exact A.filter (fun y => decide (arc x y))

@[simp] theorem mem_out {arc : α→α→Prop} {A : List α} {x y : α} :
    y∈out arc A x ↔ y∈A ∧ arc x y := by
  classical
  simp [out]

theorem out_nodup (arc : α→α→Prop) {A : List α} (nd : A.Nodup) (x : α) :
    (out arc A x).Nodup := by
  classical
  exact nd.filter _

theorem out_mono (arc : α→α→Prop) {A B : List α} (sub : A⊆B) (nd : A.Nodup) (x : α) :
    (out arc A x).length≤(out arc B x).length :=
  (out_nodup arc nd x).length_le_of_subset (fun _ h =>
    mem_out.mpr ⟨sub (mem_out.mp h).1,(mem_out.mp h).2⟩)

structure Kernel (arc : α→α→Prop) (A K : List α) : Prop where
  distinct : K.Nodup
  subset : K⊆A
  independent : ∀ x∈K, ∀ y∈K, ¬arc x y
  dominates : ∀ x∈A, x∉K → ∃ y∈K, arc x y

def Perfect (arc : α→α→Prop) (A : List α) : Prop :=
  ∀ B⊆A, B.Nodup → ∃ K, Kernel arc B K

structure Coloring (arc : α→α→Prop) (A : List α) (allowed : α→List β) where
  shade : α→Option β
  legal : ∀ x∈A, ∃ c∈allowed x, shade x=some c
  proper : ∀ x∈A, ∀ y∈A, arc x y→shade x≠shade y

variable [DecidableEq α]

/-- Removing a kernel neighbor costs at least one actual out-neighbor. -/
theorem out_loses (arc : α→α→Prop) (A K : List α) (an : A.Nodup)
    (sub : K⊆A) (x y : α) (hy : y∈K) (edge : arc x y) :
    (out arc (Hall.without A K) x).length+1≤(out arc A x).length := by
  let before := out arc A x
  let after := out arc (Hall.without A K) x
  have inB : y∈before := mem_out.mpr ⟨sub hy,edge⟩
  have inclusion : after⊆before.erase y := by
    intro z hz
    obtain ⟨zIn,arcZ⟩ := mem_out.mp hz
    obtain ⟨zA,zNo⟩ := Hall.mem_without.mp zIn
    have ne : z≠y := fun e => zNo (e.symm ▸ hy)
    exact (List.mem_erase_of_ne ne).mpr (mem_out.mpr ⟨zA,arcZ⟩)
  have count := (out_nodup arc (Hall.without_nodup an) x).length_le_of_subset inclusion
  rw [List.length_erase_of_mem inB] at count
  have pos := List.length_pos_of_mem inB
  change after.length≤before.length-1 at count
  change after.length+1≤before.length
  omega

variable [DecidableEq β]

private theorem aux (arc : α→α→Prop) (fuel : Nat) :
    ∀ (A : List α) (allowed : α→List β), A.length≤fuel → A.Nodup →
      (∀ x∈A, (allowed x).Nodup) → Perfect arc A →
      (∀ x∈A,(out arc A x).length<(allowed x).length) →
      Nonempty (Coloring arc A allowed) := by
  classical
  induction fuel with
  | zero =>
    intro A allowed length an nd perfect has
    have nil : A=[] := List.length_eq_zero_iff.mp (by omega)
    subst A
    exact ⟨⟨fun _ => none,by simp,by simp⟩⟩
  | succ m ih =>
    intro A allowed length an nd perfect has
    by_cases nil : A=[]
    · subst A
      exact ⟨⟨fun _ => none,by simp,by simp⟩⟩
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A nil
    have positive := has x hx
    have nonempty : allowed x≠[] := by intro eq; rw [eq] at positive; simp at positive
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil (allowed x) nonempty
    let B := A.filter (fun y => decide (c∈allowed y))
    have bn : B.Nodup := an.filter _
    have ba : B⊆A := fun _ h => (List.mem_filter.mp h).1
    have xb : x∈B := List.mem_filter.mpr ⟨hx,decide_eq_true hc⟩
    obtain ⟨K,kernel⟩ := perfect B ba bn
    have ka : K⊆A := fun _ h => ba (kernel.subset h)
    have used : ∀ y∈K,c∈allowed y := fun _ h => of_decide_eq_true (List.mem_filter.mp (kernel.subset h)).2
    have kn : K≠[] := by
      intro eq
      have no : x∉K := by simp [eq]
      obtain ⟨y,hy,_⟩ := kernel.dominates x xb no
      simp [eq] at hy
    let U := Hall.without A K
    let rem (y : α) := (allowed y).erase c
    have ua : U⊆A := fun _ h => (Hall.mem_without.mp h).1
    have un : U.Nodup := Hall.without_nodup an
    have step : U.length≤m := by
      have block := Hall.length_without an kernel.distinct ka
      have pos := List.length_pos_iff.mpr kn
      change K.length+U.length=A.length at block
      omega
    have oldND (y : α) (hy : y∈U) : (rem y).Nodup := (nd y (ua hy)).erase c
    have room (y : α) (hy : y∈U) : (out arc U y).length<(rem y).length := by
      have rate := has y (ua hy)
      by_cases hit : c∈allowed y
      · have yb : y∈B := List.mem_filter.mpr ⟨ua hy,decide_eq_true hit⟩
        obtain ⟨z,hz,edge⟩ := kernel.dominates y yb (Hall.mem_without.mp hy).2
        have loss := out_loses arc A K an ka y z hz edge
        change (out arc U y).length+1≤(out arc A y).length at loss
        change (out arc U y).length<((allowed y).erase c).length
        rw [List.length_erase_of_mem hit]
        omega
      · have gain := out_mono arc ua un y
        change (out arc U y).length<((allowed y).erase c).length
        rw [List.erase_of_not_mem hit]
        omega
    obtain ⟨rest⟩ := ih U rem step un oldND
      (fun S sub sn => perfect S (fun _ h => ua (sub h)) sn) room
    let shade (y : α) := if y∈K then some c else rest.shade y
    have useRest (y : α) (hy : y∈A) (not : y∉K) :
        ∃ d∈rem y, rest.shade y=some d :=
      rest.legal y (Hall.mem_without.mpr ⟨hy,not⟩)
    have notRest (y : α) (hy : y∈A) (not : y∉K) : rest.shade y≠some c := by
      obtain ⟨d,hd,eq⟩ := useRest y hy not
      intro clash
      have same : d=c := Option.some.inj (eq.symm.trans clash)
      exact (nd y hy).not_mem_erase (same ▸ hd)
    refine ⟨⟨shade,?_,?_⟩⟩
    · intro y hy
      by_cases inK : y∈K
      · exact ⟨c,used y inK,by simp [shade,inK]⟩
      · obtain ⟨d,hd,eq⟩ := useRest y hy inK
        exact ⟨d,List.mem_of_mem_erase hd,by simp [shade,inK,eq]⟩
    · intro y hy z hz edge
      by_cases inY : y∈K <;> by_cases inZ : z∈K
      · exact False.elim (kernel.independent y inY z inZ edge)
      · simpa [shade,inY,inZ,ne_comm] using notRest z hz inZ
      · simpa [shade,inY,inZ] using notRest y hy inY
      · have yr : y∈U := Hall.mem_without.mpr ⟨hy,inY⟩
        have zr : z∈U := Hall.mem_without.mpr ⟨hz,inZ⟩
        simpa [shade,inY,inZ] using rest.proper y yr z zr edge

/-- Exact list-coloring theorem of a kernel-perfect orientation. -/
theorem color (arc : α→α→Prop) (A : List α) (allowed : α→List β) (an : A.Nodup)
    (nd : ∀ x∈A,(allowed x).Nodup) (perfect : Perfect arc A)
    (enough : ∀ x∈A,(out arc A x).length<(allowed x).length) :
    Nonempty (Coloring arc A allowed) :=
  aux arc A.length A allowed (Nat.le_refl _) an nd perfect enough

end BHPT.SmallCore.KernelColor
