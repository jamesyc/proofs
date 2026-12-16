module
public import ErdosPosa.Routes

@[expose] public section
namespace ErdosPosa

/-- Truncate a walk at its first exit from A. -/
theorem RouteWalk.firstExit {V : Type} {G : Graph V} {u v : V}
    (W : RouteWalk G u v) (A : Region V) (ha : A u) (hb : ¬A v) :
    ∃ z, ¬A z ∧ ∃ p : RouteWalk G u z,
      p.length ≤ W.length ∧ (∀ x ∈ p.vertices, x ∈ W.vertices) ∧
      ∀ x ∈ p.vertices, A x ∨ x = z := by
  classical
  induction W with
  | nil _ => exact False.elim (hb ha)
  | @cons a b c h w ih =>
    by_cases hB : A b
    · obtain ⟨z,hz,p,hlen,hsub,hA⟩ := ih hB hb
      refine ⟨z,hz,.cons h p,?_,?_,?_⟩
      · change p.length+1 ≤ w.length+1
        omega
      · intro x hx
        change x ∈ a::p.vertices at hx
        change x ∈ a::w.vertices
        exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp id (hsub x))
      · intro x hx
        change x ∈ a::p.vertices at hx
        exact (List.mem_cons.mp hx).elim (fun h => Or.inl (h.symm ▸ ha)) (hA x)
    · refine ⟨b,hB,.cons h (.nil b), ?_, ?_, ?_⟩
      · change 1 ≤ w.length+1
        omega
      · intro x hx
        change x ∈ [a,b] at hx
        change x ∈ a::b::w.tailVertices
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
        exact hx.imp id Or.inl
      · intro x hx
        change x ∈ [a,b] at hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        exact hx.elim (fun (he : x = a) => Or.inl (he.symm ▸ ha)) Or.inr

structure BoundedCluster {V : Type} (G : Graph V) (F : List V) (n r : Nat) where
  vertices : List V
  nodup : vertices.Nodup
  size : vertices.length = n
  subset : vertices ⊆ F
  center : V
  containsCenter : center ∈ vertices
  spoke : ∀ v ∈ vertices, ∃ w : RouteWalk G center v,
    w.length ≤ r ∧ w.Within (fun x => x ∈ vertices)

theorem cluster_from_ball {V : Type} {G : Graph V} {F W : List V}
    {u : V} {r n : Nat} (hF : F.Nodup) (hu : u ∈ F) (hw : u ∉ W)
    (hn : 0 < n) (hr : n ≤ (ballList G F W (fun x => x = u) r).length) :
    ∃ C : BoundedCluster G F n r, ∀ v ∈ C.vertices, v ∉ W := by
  classical
  let Ball := ballList G F W (fun x => x = u) r
  have hball : n ≤ Ball.length := hr
  let Grow := fun (k : Nat) => ∃ C : BoundedCluster G Ball (k+1) r, C.center = u
  have grow (k : Nat) (hk : k+1 ≤ n) : Grow k := by
    induction k with
    | zero =>
      have h : u ∈ Ball := mem_ballList.mpr
        ⟨u,rfl,.nil u,Nat.zero_le _,fun x hx => by
          have he : x = u := List.mem_singleton.mp hx
          exact he.symm ▸ ⟨hu,hw⟩⟩
      refine ⟨{ vertices := [u], nodup := by simp, size := rfl,
                subset := fun {_} hv => (List.mem_singleton.mp hv).symm ▸ h,
                center := u, containsCenter := by simp,
                spoke := ?_ },rfl⟩
      intro v hv
      have he : v = u := List.mem_singleton.mp hv
      subst v
      exact ⟨.nil u,Nat.zero_le _,fun _ hx => hx⟩
    | succ k ih =>
      obtain ⟨C,hcenter⟩ := ih (by omega)
      have hmiss : ∃ v ∈ Ball, v ∉ C.vertices := by
        by_cases hn : ∃ v ∈ Ball, v ∉ C.vertices
        · exact hn
        · have hf : ∀ v ∈ Ball, v ∈ C.vertices := by
            intro v hv
            exact Classical.byContradiction (fun hh => hn ⟨v,hv,hh⟩)
          exact False.elim (by
            have hnd : Ball.Nodup := (ballList_sublist G F W (fun x => x=u) r).nodup hF
            have hlen := hnd.length_le_of_subset (fun {_} vh => hf _ vh)
            have hsz := C.size
            omega)
      obtain ⟨v,hv,hv'⟩ := hmiss
      obtain ⟨a,ha,w,hlen,hWithin⟩ := mem_ballList.mp hv
      change a = u at ha
      subst a
      obtain ⟨z,hz,p,hp,hsub,hallow⟩ := w.firstExit (fun x => x ∈ C.vertices)
        (hcenter ▸ C.containsCenter) hv'
      have hzBall : z ∈ Ball := mem_ballList.mpr
        ⟨u,rfl,p,Nat.le_trans hp hlen,fun x hx => hWithin x (hsub x hx)⟩
      refine ⟨{ vertices := z::C.vertices, nodup := List.nodup_cons.mpr ⟨hz,C.nodup⟩,
                size := by simp [C.size], subset := ?_, center := u,
                containsCenter := List.mem_cons_of_mem _ (hcenter ▸ C.containsCenter),
                spoke := ?_ },rfl⟩
      · intro x hx
        rcases List.mem_cons.mp hx with he | hc
        · exact he.symm ▸ hzBall
        · exact C.subset hc
      · intro x hx
        rcases List.mem_cons.mp hx with he | hc
        · subst x
          exact ⟨p,Nat.le_trans hp hlen,fun x hx => (List.mem_cons.mpr ((hallow x hx).symm))⟩
        · obtain ⟨wv,hlo,hwi⟩ := C.spoke x hc
          let P := fun a : V => ∃ pp : RouteWalk G a x, pp.length ≤ r ∧
            pp.Within (fun y => y ∈ z::C.vertices)
          have hP : P C.center := ⟨wv,hlo,fun y hy => List.mem_cons_of_mem _ (hwi y hy)⟩
          exact hcenter ▸ hP
  obtain ⟨C,_⟩ := grow (n-1) (by omega)
  have he : n-1+1 = n := by omega
  refine ⟨{ C with subset := fun {_} hv => (ballList_sublist G F W (fun x => x=u) r).subset (C.subset hv),
                    size := C.size.trans he },?_⟩
  intro v hv
  obtain ⟨_,_,w,_,hwi⟩ := mem_ballList.mp (C.subset hv)
  exact (hwi v (List.mem_cons.mpr w.end_mem)).2

theorem available_length {V : Type} {F W : List V} (hF : F.Nodup) :
    F.length ≤ (remVertices F W).length+W.length := by
  classical
  rw [←List.length_append]
  exact hF.length_le_of_subset (fun {_} hv => by
    rename_i v
    by_cases h : v ∈ W
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ (mem_selectVertices.mpr ⟨hv,h⟩))

theorem choose_allowed_seeds {V : Type} {F W : List V} {a : Nat}
    (hF : F.Nodup) (h : a+W.length ≤ F.length) :
    ∃ A : List V, A.Nodup ∧ A.length = a ∧ ∀ v ∈ A, v ∈ F ∧ v ∉ W := by
  let allowed := remVertices F W
  let seed := allowed.take a
  have ha : a ≤ allowed.length := by change a ≤ (remVertices F W).length; have := available_length hF (W := W); omega
  refine ⟨seed, (List.take_sublist _ _).nodup ((remVertices_sublist F W).nodup hF),
    ?_, fun v hv => ?_⟩
  · simpa [seed] using Nat.min_eq_left ha
  · exact mem_selectVertices.mp ((List.take_sublist _ _).subset hv)

theorem seed_ball_zero_size {V : Type} {G : Graph V} {F W A : List V}
    (hF : F.Nodup) (hA : A.Nodup) (hsafe : ∀ v ∈ A, v ∈ F ∧ v ∉ W) :
    (ballList G F W (fun v => v ∈ A) 0).length = A.length := by
  have he : ∀ v, v ∈ ballList G F W (fun v => v ∈ A) 0 ↔ v ∈ A := by
    intro v
    rw [mem_ballList,routeBall_zero]
    exact ⟨fun h => h.1,fun h => ⟨h,hsafe v h⟩⟩
  exact Nat.le_antisymm ((ballList_sublist G F W (fun v => v ∈ A) 0 |>.nodup hF).length_le_of_subset
      (fun {_} hv => (he _).mp hv))
    (hA.length_le_of_subset (fun {_} hv => (he _).mpr hv))

private theorem flat_bound {A B : Type} (xs : List A) (f : A → List B) (n : Nat)
    (h : ∀ a ∈ xs, (f a).length ≤ n) : (xs.flatMap f).length ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have h₁ := h x (by simp)
    have h₂ := ih (fun y hy => h y (by simp [hy]))
    omega

theorem choose_big_center_ball {V : Type} {G : Graph V} {F W A : List V}
    {r s : Nat} (hF : F.Nodup) (hs : 0 < s)
    (size : A.length*s ≤ (ballList G F W (fun v => v ∈ A) r).length)
    (hA : 0 < A.length) :
    ∃ u ∈ A, s ≤ (ballList G F W (fun v => v=u) r).length := by
  classical
  by_cases h : ∃ u ∈ A, s ≤ (ballList G F W (fun v => v=u) r).length
  · exact h
  · have hsmall : ∀ u ∈ A, (ballList G F W (fun v => v=u) r).length ≤ s-1 :=
      fun u hu => by
        have he : ¬s ≤ (ballList G F W (fun v => v=u) r).length :=
          fun hp => h ⟨u,hu,hp⟩
        omega
    let monoBall := fun u => ballList G F W (fun v => v=u) r
    have hcover : (ballList G F W (fun v => v ∈ A) r) ⊆ A.flatMap monoBall := by
      intro v hv
      obtain ⟨a,ha,wa,hlen,hwa⟩ := mem_ballList.mp hv
      exact List.mem_flatMap.mpr ⟨a,ha,mem_ballList.mpr ⟨a,rfl,wa,hlen,hwa⟩⟩
    have hsub := ((ballList_sublist G F W (fun v => v ∈ A) r).nodup hF).length_le_of_subset hcover
    have hbound := flat_bound A monoBall (s-1) hsmall
    have hbad := Nat.mul_lt_mul_of_pos_left (show s-1 < s by omega) hA
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans size (Nat.le_trans hsub hbound)) hbad)

structure ClusterPacking {V : Type} (G : Graph V) (F : List V) (s r t : Nat) where
  cluster : Fin t → BoundedCluster G F s r
  disjoint : ∀ {i j v}, v ∈ (cluster i).vertices → v ∈ (cluster j).vertices → i=j

theorem greedy_clusters {V : Type} {G : Graph V} {F : List V} {s r t : Nat}
    (provider : ∀ W : List V, W.length ≤ t*s →
      ∃ C : BoundedCluster G F s r, ∀ v ∈ C.vertices, v ∉ W) :
    Nonempty (ClusterPacking G F s r t) := by
  have grow : ∀ k, k ≤ t → Nonempty (ClusterPacking G F s r k) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨⟨Fin.elim0,fun {i} => Fin.elim0 i⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨C⟩ := ih (by omega)
      let W := (List.finRange k).flatMap (fun i => (C.cluster i).vertices)
      have hw : W.length ≤ t*s :=
        Nat.le_trans (flat_bound _ _ s (fun i _ => Nat.le_of_eq (C.cluster i).size))
          (Nat.mul_le_mul_right s (by simp; omega))
      obtain ⟨Z,hd⟩ := provider W hw
      refine ⟨{ cluster := Fin.cases Z C.cluster, disjoint := ?_ }⟩
      intro i j v
      refine Fin.cases ?_ (fun a => ?_) i
      · refine Fin.cases ?_ (fun b => ?_) j
        · intro _ _
          rfl
        · intro hz hC
          exact False.elim (hd _ hz (List.mem_flatMap.mpr ⟨b,List.mem_finRange b,hC⟩))
      · refine Fin.cases ?_ (fun b => ?_) j
        · intro hC hz
          exact False.elim (hd _ hz (List.mem_flatMap.mpr ⟨a,List.mem_finRange a,hC⟩))
        · intro ha hb
          exact congrArg Fin.succ (C.disjoint ha hb)
  exact grow _ (Nat.le_refl _)

end ErdosPosa
