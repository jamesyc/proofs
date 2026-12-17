module
public import BHPT.SmallCoreNormalize
public import BHPT.Padding

@[expose] public section
namespace BHPT.SmallCore.Regular
variable {F : Family m} {n R : Nat} {δ : Rat}

/-- A slot starts with no real edge. Its sole vertex is identified with
the first occupant. Thus the initialization costs neither mass nor stock. -/
private def point : Tree where
  order := 1
  nonempty := by decide
  graph := Edge.graphComplete 1
  connected := by
    intro x y
    have e : x=y := by omega
    subst y
    exact ⟨⟨[],trivial,rfl,by simp⟩⟩
  acyclic := by
    intro x y p q
    exact (p.short_path_tail (by decide)).trans (q.short_path_tail (by decide)).symm

/-- Original occurrence IDs are pushed into exactly their assigned bin.
This captures a many-way wedge even for singleton guests or empty bins. -/
structure Merged (F : Family m) (a : Fin m→Fin b) where
  family : Family b
  map : Refinement F family
  named : map.target=a
  edges : ∀ y,(family y).size=binLoad (fun i => (F i).size) a y
  cores : ∀ y,(family y).coreExcess=binLoad (fun i => (F i).coreExcess) a y

theorem merge (F : Family m) (a : Fin m→Fin b) : Nonempty (Merged F a) := by
  induction m with
  | zero =>
    let G : Family b := fun _ => point
    let r : Refinement F G := {
      target := a
      embed := fun i => Fin.elim0 i
      edgeInside := fun i => Fin.elim0 i
      separate := by intro o; exact Fin.elim0 o.1 }
    refine ⟨⟨G,r,rfl,?_,?_⟩⟩
    · intro y
      change point.size=_
      rw [binLoad,series_zero]
      decide
    · intro y
      change point.coreExcess=_
      rw [binLoad,series_zero]
      decide
  | succ m ih =>
    let T := F 0
    let tail : Family m := fun i => F i.succ
    let rest : Fin m→Fin b := fun i => a i.succ
    obtain ⟨M⟩ := ih tail rest
    let G := M.family
    let j := a 0
    obtain ⟨x,xsite⟩ := core_site_exists T
    obtain ⟨y,ysite⟩ := core_site_exists (G j)
    let W := wedgeTree T (G j) x y
    let H := absorbFirst T G j x y
    have eqF : prependGuest T tail = F := by
      funext i
      refine Fin.cases ?_ (fun t => ?_) i <;> rfl
    have witness : ∃ r : Refinement (prependGuest T tail) H,r.target=a := by
      refine ⟨(M.map.keepFirst T).trans (absorb_refinement T G j x y),?_⟩
      funext k
      refine Fin.cases ?_ (fun i => ?_) k
      · rfl
      · change M.map.target i=a i.succ
        rw [M.named]
    rw [eqF] at witness
    obtain ⟨r,rname⟩ := witness
    have exact_stock (f : Tree→Nat) (w : f W=f T+f (G j))
        (old : ∀ z,f (G z)=binLoad (fun i => f (tail i)) rest z)
        (z : Fin b) : f (H z)=binLoad (fun i => f (F i)) a z := by
      change f (replaceGuest G j W z)=_
      rw [binLoad,series_succ]
      change _=(if j=z then f T else 0)+binLoad (fun i => f (tail i)) rest z
      rw [← old z]
      by_cases h : z=j
      · subst z
        rw [replace_same,ite_eq_left rfl,w]
      · rw [replace_other _ _ h,ite_eq_right (Ne.symm h),Nat.zero_add]
    exact ⟨⟨H,r,rname,exact_stock Tree.size (wedge_size _ _ _ _) M.edges,
      exact_stock Tree.coreExcess (core_excess_wedge _ _ _ _ xsite ysite) M.cores⟩⟩

theorem Merged.total {a : Fin m→Fin b} (M : Merged F a) :
    totalEdges M.family=totalEdges F := by
  unfold totalEdges
  rw [show (fun i => (M.family i).size)=binLoad (fun i => (F i).size) a from funext M.edges,
    sum_binLoad]

end BHPT.SmallCore.Regular
