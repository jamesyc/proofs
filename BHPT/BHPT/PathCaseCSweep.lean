module
public import BHPT.PathCaseCOwned

@[expose] public section

/-! Execute the whole already-named C list on the actual residual.
The induction updates real unused edges and real host/guest counts;
all inequalities refer to the fixed original inventory. -/

namespace BHPT.PathCase.CPrecharge
open BHPT.SmallCore

variable {v g : Nat} {G : Graph v}

structure Work (G : Graph v) (g : Nat) where
  serial : Nat
  guest : Fin g
  length : Nat
  anchors : FixedMenu v length
  free : Fin (length+1)→Fin v→Bool
  live : anchors.heldEdges⊆G.edges

namespace Work
variable (J : Work G g)

structure Bill where
  job : Work G g
  walk : Run G job.length
  fixed : ∀ i∈job.anchors.fixed,walk.site i=job.anchors.names i
  free : ∀ i∉job.anchors.fixed,job.free i (walk.site i)=true

def Bill.entry (B : Bill (G:=G) (g:=g)) : Entry G g :=
  ⟨B.job.guest,B.job.length,B.walk,B.job.anchors.fixed⟩

def Bill.separate (A B : Bill (G:=G) (g:=g)) : Prop :=
  ∀ i j,A.job.guest=B.job.guest→A.walk.site i=B.walk.site j→False

def fixedSites (J : Work G g) : List (Fin v) :=
  J.anchors.fixed.map J.anchors.names

theorem Bill.entry_hold (B : Bill (G:=G) (g:=g)) : held B.entry=B.job.fixedSites := by
  exact List.map_congr_left B.fixed

def plannedGuests (W : List (Work G g)) : List (Fin g) := W.map Work.guest
def plannedSites (W : List (Work G g)) : List (Fin v) := W.flatMap fixedSites
def plannedEdges (W : List (Work G g)) : List (Edge v) := W.flatMap fun J => J.anchors.heldEdges

def entries (W : List (Bill (G:=G) (g:=g))) := W.map Bill.entry

theorem entries_plan (W : List (Bill (G:=G) (g:=g))) :
    planned (entries W)=plannedSites (W.map Bill.job) := by
  simp only [planned,entries,plannedSites,List.flatMap_map]
  apply congrArg List.flatten
  exact List.map_congr_left (fun B _ => B.entry_hold)

theorem entries_guests (W : List (Bill (G:=G) (g:=g))) :
    (entries W).map Entry.guest=plannedGuests (W.map Bill.job) := by
  simp only [entries,plannedGuests,List.map_map]
  rfl

structure Input (W : List (Work G g)) (ignore : List (Fin v))
    (r f d rows hot maxLen : Nat) : Prop where
  jobsDistinct : W.Nodup
  fixedApart : ∀ A∈W,∀ B∈W,A≠B → A.guest=B.guest →
    ∀ i∈A.anchors.fixed,∀ j∈B.anchors.fixed,A.anchors.names i≠B.anchors.names j
  freeAvoids : ∀ A∈W,∀ B∈W, A.guest=B.guest →
    ∀ i j, j∈B.anchors.fixed → A.free i (B.anchors.names j)=false
  keepDistinct : (plannedEdges W).Nodup
  fixedCap : ∀ x∉ignore,column (plannedSites W) x≤f
  edgeCap : ∀ x∉ignore,edgeIncidence x (plannedEdges W)≤d
  guestCap : ∀ a,column (plannedGuests W) a≤rows
  lengths : ∀ J∈W,J.length+1≤maxLen
  budget : W.length*maxLen<(hot+1)*r
  earlier : ∀ J∈W,∀ i∉J.anchors.fixed,∀ b∈J.anchors.fixed,
    (PathMenu.line J.length).Adj i b→J.anchors.names b∉ignore
  room : ∀ J∈W,∀ i∉J.anchors.fixed,∀ Y : List (Fin v),
    Y.Nodup→Y.length≤2→(∀ x∈Y,x∉ignore) →
      J.length+1+(hot+rows*maxLen+ignore.length)+2*(2*(r+f)+d) <
        (PathMenu.eligible G J.free i Y).length

theorem countP_sub {α : Type} (L R : List α) (p : α→Bool)
    (nd : L.Nodup) (sub : L⊆R) : L.countP p≤R.countP p := by
  simp only [List.countP_eq_length_filter]
  have d : (L.filter p).Nodup := nd.filter _
  exact d.length_le_of_subset (fun _ h => List.mem_filter.mpr
    ⟨sub (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩)

private theorem flatMap_countp_perm {α β : Type} {A B : List α}
    (p : A.Perm B) (f : α→List β) (g : β→Bool) :
    (A.flatMap f).countP g=(B.flatMap f).countP g :=
  (List.Perm.flatMap_right f p).countP_eq g

theorem sweep (W : List (Work G g)) (ignore : List (Fin v))
    (r f d rows hot maxLen : Nat) (H : Input W ignore r f d rows hot maxLen) :
    ∃ paid : List (Bill (G:=G) (g:=g)),(paid.map Bill.job).Perm W ∧
      (physical (entries paid)).Nodup ∧ paid.Pairwise Bill.separate ∧
      plannedEdges W⊆physical (entries paid) ∧
      (∀ x,column (visits (entries paid)) x≤r+column (plannedSites W) x) := by
  have go (todo : List (Work G g)) : ∀ (P : List (Bill (G:=G) (g:=g))),
      (P.map Bill.job++todo).Perm W →
      (physical (entries P)).Nodup → P.Pairwise Bill.separate →
      (∀ x,column (visits (entries P)) x≤r+column (planned (entries P)) x) →
      (∀ e∈plannedEdges todo,e∉physical (entries P)) →
      ∃ Q : List (Bill (G:=G) (g:=g)),(Q.map Bill.job).Perm W ∧
        (physical (entries Q)).Nodup ∧ Q.Pairwise Bill.separate ∧
        plannedEdges W⊆physical (entries Q) ∧
        (∀ x,column (visits (entries Q)) x≤r+column (plannedSites W) x) := by
    induction todo with
    | nil =>
      intro P hP nd noReuse cost unused
      have e : (P.map Bill.job).Perm W := by simpa using hP
      refine ⟨P,e,nd,noReuse,?_,?_⟩
      · intro x hx
        have u := (List.Perm.flatMap_right (fun J => J.anchors.heldEdges) e).mem_iff.mpr hx
        obtain ⟨J,m,h⟩ := List.mem_flatMap.mp u
        obtain ⟨B,hB,rfl⟩ := List.mem_map.mp m
        exact List.mem_flatMap.mpr ⟨B.entry,List.mem_map.mpr ⟨B,hB,rfl⟩,
          B.job.anchors.spent B.walk B.fixed h⟩
      · intro x
        have z := cost x
        rw [entries_plan,show column (plannedSites (P.map Bill.job)) x=
          column (plannedSites W) x from flatMap_countp_perm e fixedSites (· == x)] at z
        exact z
    | cons J todo ih =>
      intro P hP nd noReuse cost unused
      let L := entries P
      let other := plannedEdges todo
      have Jm : J∈W := hP.subset (List.mem_append_right _ (by simp))
      have plannedBound (x : Fin v) (hx : x∉ignore) : column (planned L) x≤f := by
        rw [entries_plan]
        have e := flatMap_countp_perm hP fixedSites (· == x)
        simp only [List.flatMap_append,List.countP_append] at e
        exact Nat.le_trans (by
          change (plannedSites (P.map Bill.job)).countP (· == x)≤column (plannedSites W) x
          unfold column
          exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)) (H.fixedCap x hx)
      have others : ∀ x∉ignore,edgeIncidence x other≤d := by
        intro x hx
        have all := List.Perm.flatMap_right (fun J => J.anchors.heldEdges) hP
        have n := all.nodup_iff.mpr H.keepDistinct
        have sub : other⊆plannedEdges W := by
          intro e h
          exact all.subset (List.mem_flatMap.mpr (by
            obtain ⟨p,pm,em⟩ := List.mem_flatMap.mp h
            exact ⟨p,List.mem_append_right _ (List.mem_cons_of_mem _ pm),em⟩))
        have on : other.Nodup := by
          rw [List.flatMap_append,List.flatMap_cons] at n
          exact (List.nodup_append.mp (List.nodup_append.mp n).2.1).2.1
        exact Nat.le_trans (by
          unfold edgeIncidence
          rw [←List.countP_eq_length_filter,←List.countP_eq_length_filter]
          exact countP_sub _ _ _ on sub) (H.edgeCap x hx)
      have apart : ∀ e∈J.anchors.heldEdges,e∉other := by
        have all := List.Perm.flatMap_right (fun J : Work G g => J.anchors.heldEdges) hP
        have n := all.nodup_iff.mpr H.keepDistinct
        rw [List.flatMap_append,List.flatMap_cons] at n
        exact fun e h b => (List.nodup_append.mp (List.nodup_append.mp n).2.1).2.2 e h e b rfl
      have openHeld : ∀ e∈J.anchors.heldEdges,e∉physical L++other := by
        intro e he used
        rcases List.mem_append.mp used with a|b
        · exact unused e (List.mem_flatMap.mpr ⟨J,by simp,he⟩) a
        · exact apart e he b
      let I := J.anchors.embedFixed _ (J.anchors.held_live G _ _ J.live openHeld)
      have ck : (P.length+todo.length+1)=W.length := by
        have e := hP.length_eq
        simp only [List.length_append,List.length_map,List.length_cons] at e
        omega
      have paySize : L.length*maxLen<(hot+1)*r := by
        rw [show L.length=P.length by simp [L,entries]]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show P.length≤W.length by omega)) H.budget
      have payGuest : (L.filter fun p => p.guest==J.guest).length≤rows := by
        rw [←List.countP_eq_length_filter]
        have e := (hP.map Work.guest).countP_eq (· == J.guest)
        simp only [List.map_append,List.countP_append] at e
        have q := H.guestCap J.guest
        change ((W.map Work.guest).countP (· == J.guest))≤rows at q
        have E : L.countP (fun p => p.guest==J.guest)=(List.map Work.guest (List.map Bill.job P)).countP (· == J.guest) := by
          simp [L,entries,List.countP_map,List.map_map,Function.comp_def,Bill.entry]
        omega
      have paidSizes : ∀ A∈L,A.length+1≤maxLen := by
        intro A h
        obtain ⟨B,hB,rfl⟩ := List.mem_map.mp h
        exact H.lengths B.job (hP.subset (List.mem_append_left _
          (List.mem_map.mpr ⟨B,hB,rfl⟩)))
      obtain ⟨R,endpoints,new,edges,spend⟩ := push L other J.guest J.anchors.fixed
        J.anchors.distinct I J.free ignore r f d rows hot maxLen cost plannedBound others
        (H.earlier J Jm) paidSizes payGuest paySize (H.room J Jm)
      let B : Bill (G:=G) (g:=g) := ⟨J,R,endpoints,fun i hi => (new i hi).1⟩
      have pj : ((B::P).map Bill.job++todo).Perm W := by
        change (J::(P.map Bill.job++todo)).Perm W
        exact List.perm_middle.symm.trans hP
      have Wd : (physical (entries (B::P))).Nodup := by
        change (R.edges++physical L).Nodup
        exact List.nodup_append.mpr ⟨R.edges_distinct,nd,fun e eh p ph eq =>
          edges e eh (List.mem_append_left _ (eq.symm ▸ ph))⟩
      have u : ∀ e∈plannedEdges todo,e∉physical (entries (B::P)) := by
        intro e he h
        change e∈R.edges++physical L at h
        rcases List.mem_append.mp h with a|b
        · exact edges e a (List.mem_append_right _ he)
        · exact unused e (List.mem_flatMap.mpr (by
            obtain ⟨p,hp,ep⟩ := List.mem_flatMap.mp he
            exact ⟨p,List.mem_cons_of_mem _ hp,ep⟩)) b
      have sep : (B::P).Pairwise Bill.separate := by
        refine List.pairwise_cons.mpr ⟨?_,noReuse⟩
        intro Q hQ i j row eq
        have e0 : Q.job∈W := hP.subset (List.mem_append_left _
          (List.mem_map.mpr ⟨Q,hQ,rfl⟩))
        have allUnique := (List.nodup_append.mp (hP.nodup_iff.mpr H.jobsDistinct)).2.2
        have neq : J≠Q.job := fun k => allUnique Q.job
          (List.mem_map.mpr ⟨Q,hQ,rfl⟩) J (by simp) k.symm
        by_cases i0 : i∈J.anchors.fixed
        · by_cases j0 : j∈Q.job.anchors.fixed
          · exact H.fixedApart J Jm Q.job e0 neq row i i0 j j0
              ((B.fixed i i0).symm.trans (eq.trans (Q.fixed j j0)))
          · have f := Q.free j j0
            have f' := H.freeAvoids Q.job e0 J Jm row.symm j i i0
            rw [←B.fixed i i0,eq] at f'
            exact Bool.noConfusion (f.symm.trans f')
        · have h := (new i i0).2
          have q : Q.entry∈L := List.mem_map.mpr ⟨Q,hQ,rfl⟩
          have m : B.walk.site i∈guestBan L J.guest := by
            apply List.mem_flatMap.mpr
            refine ⟨Q.entry,List.mem_filter.mpr ⟨q,beq_iff_eq.mpr row.symm⟩,?_⟩
            exact List.mem_map.mpr ⟨j,List.mem_finRange _,eq.symm⟩
          exact h (List.mem_append_left _ (List.mem_append_right _ m))
      exact ih (B::P) pj Wd sep spend u
  exact go W [] (by simp) (by simp [entries,physical]) .nil
    (fun _ => by simp [entries,visits,planned,column]) (by simp [entries,physical])

end Work
end BHPT.PathCase.CPrecharge
