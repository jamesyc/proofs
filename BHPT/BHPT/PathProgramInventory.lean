module
public import BHPT.PathCaseAPreRawMenu

@[expose] public section

/-! A single bounded roster of graph stars, guest-masked stars and
column intersections. No observer depends on the odd host, the later
pairing or the paid matching. -/
namespace BHPT.PathCase
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge
variable {g v : Nat}

def RawStar.bare (X : List (Fin v)) (nd : X.Nodup) : RawStar v g :=
  ⟨X,[],nd,by simp⟩

def RawColumn.allSeats (I : List (Fin g)) (nI : I.Nodup)
    (X : List (Fin v)) (nd : X.Nodup) : RawColumn v g :=
  ⟨I,X.map (fun x=>(x,true)),nI,by simpa [Function.comp_def] using nd⟩

namespace RawThin

def introWords (v : Nat) : List (List (Fin v)) :=
  ((List.range 9).flatMap (labelTuples v)).filter (fun X=>decide X.Nodup)

theorem intro_words_full (X : List (Fin v)) (nd : X.Nodup) (len : X.length≤8) :
    X∈introWords v :=
  List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (by omega : X.length<9),
    label_tuple_complete X⟩,decide_eq_true nd⟩

theorem intro_words_eligible {X : List (Fin v)} (h : X∈introWords v) :
    X.Nodup ∧ X.length≤8 := by
  obtain ⟨m,n⟩ := List.mem_filter.mp h
  obtain ⟨k,w,r⟩ := List.mem_flatMap.mp m
  have := List.mem_range.mp w
  exact ⟨of_decide_eq_true n,by rw [label_tuple_length r];omega⟩

theorem intro_words_count (v0 : 0<v) : (introWords v).length≤9*v^8 := by
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  rw [List.length_flatMap]
  suffices h : ∀ (L : List Nat), (∀ i∈L,i≤8) →
      (L.map (fun i=>(labelTuples v i).length)).sum≤L.length*v^8 by
    simpa only [List.length_range] using h (List.range 9) fun i m=>by have := List.mem_range.mp m;omega
  intro L
  induction L with
  | nil => simp
  | cons i L ih =>
    intro h
    rw [List.map_cons,List.sum_cons,label_tuple_count,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm _ (v^8)]
    exact Nat.add_le_add (Nat.pow_le_pow_right v0 (h i (by simp)))
      (ih (fun j m=>h j (List.mem_cons_of_mem _ m)))

variable (J₀ J₁ J₂ : List (Fin g)) (n₀ : J₀.Nodup) (n₁ : J₁.Nodup) (n₂ : J₂.Nodup)

def introRow (X : List (Fin v)) (nd : X.Nodup) : List (RawQuery v g) :=
  .neighbors (RawStar.bare X nd) ::
  .column (RawColumn.allSeats J₀ n₀ X nd) ::
  .column (RawColumn.allSeats J₁ n₁ X nd) ::
  .column (RawColumn.allSeats J₂ n₂ X nd) ::
  (List.finRange g).map (fun i=>.neighbors (RawStar.room i X nd))

def introMenu : List (RawQuery v g) :=
  (introWords v).attach.flatMap fun X=>introRow J₀ J₁ J₂ n₀ n₁ n₂ X.val (intro_words_eligible X.2).1

theorem intro_row_mem (X : List (Fin v)) (nd : X.Nodup) (len : X.length≤8) :
    introRow J₀ J₁ J₂ n₀ n₁ n₂ X nd ⊆ introMenu J₀ J₁ J₂ n₀ n₁ n₂ := by
  intro t m
  let Y : {X // X∈introWords v} := ⟨X,intro_words_full X nd len⟩
  exact List.mem_flatMap.mpr ⟨Y,List.mem_attach _ _,m⟩

theorem intro_rank (t : RawQuery v g) (m : t∈introMenu J₀ J₁ J₂ n₀ n₁ n₂) :
    t.rank≤9 := by
  obtain ⟨X,_,m⟩ := List.mem_flatMap.mp m
  have l := (intro_words_eligible X.property).2
  simp only [introRow,List.mem_cons,List.mem_map] at m
  rcases m with rfl|rfl|rfl|rfl|⟨i,_,rfl⟩ <;>
    simp only [RawQuery.rank,RawStar.bare,RawStar.room,RawColumn.allSeats,List.length_map,
      List.length_cons,List.length_nil] <;>omega

theorem intro_count (big : 16≤v) (few : g≤2*v) :
    (introMenu (v:=v) J₀ J₁ J₂ n₀ n₁ n₂).length≤v^11 := by
  have v0 := Nat.lt_of_lt_of_le (by decide : 0<16) big
  simp only [introMenu,List.length_flatMap,introRow,List.length_cons,List.length_map,List.length_finRange,
    DegreeLedger.sum_map_const,List.length_attach]
  rw [Nat.mul_comm _ (introWords v).length]
  refine Nat.le_trans (Nat.mul_le_mul (intro_words_count v0) (show g+1+1+1+1≤3*v by omega)) ?_
  have z : 9*3≤v*v := Nat.le_trans (by decide) (Nat.mul_le_mul big big)
  calc
    _ = (9*3)*(v^8*v) := by ac_rfl
    _ ≤ (v*v)*(v^8*v) := Nat.mul_le_mul_right _ z
    _ = v^11 := by rw [Nat.pow_succ v 10,Nat.pow_succ v 9,Nat.pow_succ v 8];ac_rfl


variable (J : List (Fin g)) (nJ : J.Nodup)

/-- Four-arm test used by the parity payment, with both parent
centres and both guests chosen before any physical labels are observed. -/
def jointStar (X : List (Fin v)) (Y : List (Fin g)) (p : X.Nodup) (q : Y.Nodup) : RawStar v g :=
  ⟨X,Y.map (fun i=>(i,true)),p,by simpa [Function.comp_def] using q⟩

def jointRooms (v g : Nat) : List (RawQuery v g) :=
  (OneTwo (List.finRange v)).attach.flatMap fun X=>
    (OneTwo (List.finRange g)).attach.map fun Y=>
      .neighbors (jointStar X.val Y.val (OneTwo.nd X.property) (OneTwo.nd Y.property))

theorem joint_rooms_full (X : List (Fin v)) (Y : List (Fin g)) (p : X.Nodup) (q : Y.Nodup)
    (m : X.length≤2) (n : Y.length≤2) :
    RawQuery.neighbors (jointStar X Y p q)∈jointRooms v g := by
  let A : {t // t∈OneTwo (List.finRange v)} := ⟨X,OneTwo.full (fun _ _=>List.mem_finRange _) p m⟩
  let B : {t // t∈OneTwo (List.finRange g)} := ⟨Y,OneTwo.full (fun _ _=>List.mem_finRange _) q n⟩
  exact List.mem_flatMap.mpr ⟨A,List.mem_attach _ _,List.mem_map.mpr ⟨B,List.mem_attach _ _,rfl⟩⟩

theorem joint_rooms_rank (t : RawQuery v g) (m : t∈jointRooms v g) : t.rank≤4 := by
  obtain ⟨X,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨Y,_,rfl⟩ := List.mem_map.mp m
  have h := OneTwo.rank X.property
  have k := OneTwo.rank Y.property
  simp only [RawQuery.rank,jointStar,List.length_map]
  omega

theorem joint_rooms_size (big : 16≤v) (few : g≤2*v) : (jointRooms v g).length≤v^6 := by
  have aux (n : Nat) (h : n≤2*v) : (OneTwo (List.finRange n)).length≤v^3 := by
    have size := OneTwo.size (List.finRange n)
    rw [List.length_finRange] at size
    have a : n*n≤4*(v*v) := Nat.le_trans (Nat.mul_le_mul h h) (by
      rw [show 4=(2:Nat)*2 by rfl]; exact Nat.le_of_eq (by ac_rfl))
    have b : v≤v*v := Nat.le_mul_of_pos_right _ (by omega)
    have d := Nat.mul_le_mul_right (v*v) big
    rw [show v^3 = v*(v*v) by rw [Nat.pow_succ,Nat.pow_two,Nat.mul_comm]]
    omega
  simp only [jointRooms,List.length_flatMap,List.length_map,List.length_attach,
    DegreeLedger.sum_map_const]
  rw [show v^6 = v^3*v^3 from Nat.pow_add v 3 3]
  exact Nat.mul_le_mul (aux g few) (aux v (by omega))

def fullRawMenu : List (RawQuery v g) :=
  (pathRawMenu J J₂ nJ n₂ ++ jointRooms v g) ++ introMenu J₀ J₁ J₂ n₀ n₁ n₂

theorem full_rank (t : RawQuery v g) (m : t∈fullRawMenu J₀ J₁ J₂ n₀ n₁ n₂ J nJ) : t.rank≤9 := by
  rcases List.mem_append.mp m with h|h
  · rcases List.mem_append.mp h with a|a
    · exact Nat.le_trans (path_raw_rank J J₂ nJ n₂ t a) (by decide)
    · exact Nat.le_trans (joint_rooms_rank t a) (by decide)
  · exact intro_rank J₀ J₁ J₂ n₀ n₁ n₂ t h

theorem full_sample_size (big : 16≤v) (few : g≤2*v) (K : Nat) (exp : 89≤K) :
    (fullRawMenu (v:=v) J₀ J₁ J₂ n₀ n₁ n₂ J nJ).length+v≤(sampleScale v)^K := by
  have old := path_raw_sample_size J J₂ nJ n₂ big few 48 (by decide)
  have joint := sample_scale_test_count _ _ 6 big (joint_rooms_size big few)
  have fresh := sample_scale_test_count _ _ 11 big (intro_count J₀ J₁ J₂ n₀ n₁ n₂ big few)
  have sq : 2≤sampleScale v := by
    have z := (Nat.le_log2 (by omega : v≠0)).mpr (show 2^4≤v from big)
    exact Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 1≤v.log2/4 by omega)
  have c : 2*(sampleScale v)^88≤(sampleScale v)^89 := by
    rw [Nat.pow_succ,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ sq
  change (introMenu (v:=v) J₀ J₁ J₂ n₀ n₁ n₂).length≤(sampleScale v)^88 at fresh
  change (jointRooms v g).length≤(sampleScale v)^48 at joint
  have half : 2*(sampleScale v)^48≤(sampleScale v)^88 := by
    refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by omega : 0<sampleScale v) (show 49≤88 by decide))
    rw [Nat.pow_succ,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ sq
  rw [fullRawMenu,List.length_append,List.length_append]
  exact Nat.le_trans (by omega) (Nat.le_trans c (Nat.pow_le_pow_right (by omega) exp))

end RawThin
end BHPT.PathCase
