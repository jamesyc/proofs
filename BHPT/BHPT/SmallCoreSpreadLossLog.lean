module
public import BHPT.SmallCoreSpreadReopen
public import BHPT.SmallCoreExceptionalSpreadNativeContinuation
public import BHPT.SmallCoreExceptionalSpreadGreedy

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.SpreadMarch
open Assisted DiffuseOwner ExceptionalSpread SiteInventory RegularGreedy
open Assisted.CoreRun

variable {w d n b p : Nat} {S : Fin d→Nat} {L : List (Move d)}

theorem interior_cap (legal : Legal S L) (dp : 0<d) (initial : ∀ y,S y≤200*p)
    (cost : mass (List.finRange d) S+weight L≤101*p*d)
    (small : ∀ e∈L,e.weight≤p)
    (many : ∀ e∈L,3*d≤4*e.allowed.length ∧ e.allowed.Nodup) :
    ∀ y,final S L y≤200*p := by
  intro y
  by_cases grew : S y<final S L y
  · obtain ⟨e,em,_,gap⟩ := legal.lastRecipient y grew
    obtain ⟨large,nd⟩ := many e em
    have val := small e em
    have a := mass_sub nd (List.nodup_finRange d) (fun x _ => List.mem_finRange x) (final S L)
    rw [total_final] at a
    have t := DegreeLedger.sum_map_le e.allowed (fun _ => final S L y-e.weight)
      (final S L) (fun x hx => Nat.sub_le_iff_le_add.mpr (gap x hx))
    change mass e.allowed (fun _ => final S L y-e.weight)≤_ at t
    rw [mass_const] at t
    have upper := Nat.le_trans t (Nat.le_trans a cost)
    have h : 3*(final S L y-e.weight)*d≤4*(101*p)*d := by
      calc
        _ = (final S L y-e.weight)*(3*d) := by ac_rfl
        _ ≤ (final S L y-e.weight)*(4*e.allowed.length) := Nat.mul_le_mul_left _ large
        _ = 4*((final S L y-e.weight)*e.allowed.length) := by ac_rfl
        _ ≤ 4*(101*p*d) := Nat.mul_le_mul_left _ upper
        _ = _ := by ac_rfl
    have v := Nat.le_of_mul_le_mul_right h dp
    omega
  exact Nat.le_trans (by omega) (initial y)

theorem lost_budget {busy neighbors lost : Nat} (np : 0<n)
    (scale : 10^30*b≤n) (active : p≤20*d)
    (occ : 10^50*busy≤200*p) (touch : n*neighbors≤100*b*(200*p))
    (bill : lost≤busy*(101*p)+neighbors*(1101*p)) :
    20000*lost≤p*d := by
  have a : 10^30*(100*b*(200*p))≤n*(20000*p) := by
    calc
      _ = (10^30*b)*(20000*p) := by rw [show (20000:Nat)=100*200 by decide];ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ scale
  have nh : 10^30*neighbors≤20000*p := by
    apply Nat.le_of_mul_le_mul_left _ np
    rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ touch) a
  calc
    _ ≤ 20000*(busy*(101*p)+neighbors*(1101*p)) := Nat.mul_le_mul_left _ bill
    _ = p*(20000*(101*busy+1101*neighbors)) := by
      rw [Nat.mul_add,Nat.mul_add 20000 (101*busy),Nat.mul_add p]
      congr 1 <;> ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem mass_sublist {l m : List α} (h : l.Sublist m) (cost : α→Nat) : mass l cost≤mass m cost := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons _ _ ih => exact Nat.add_le_add_left ih _

structure LossLog (Q : List (Fin w)) (p : Nat) (j : Fin d)
    (book child : List (Fin w×Nat)) (x : Fin w) (L : List (Move d)) : Prop where
  bound : ∃ c, 10^50*c≤forestLoad book x ∧
    omitted L (allowedAt j)≤c*(101*p)+mass Q (forestLoad child)

variable {book book' child child' : List (Fin w×Nat)} {U V Y : List (Fin w)}
    {x : Fin w} {j : Fin d} {M : List (Move d)}

theorem LossLog.widen (a : LossLog U p j book child x L)
    (sub : U.Sublist V) : LossLog V p j book child x L := by
  obtain ⟨c,h,b⟩ := a.bound
  exact ⟨c,h,Nat.le_trans b (Nat.add_le_add_left (mass_sublist sub _) _)⟩

theorem LossLog.perm (a : LossLog U p j book child x L)
    (perm : U.Perm V) : LossLog V p j book child x L := by
  obtain ⟨c,h,b⟩ := a.bound
  refine ⟨c,h,?_⟩
  unfold mass at *
  rwa [←(perm.map _).sum_nat]

theorem LossLog.add (a : LossLog U p j book child x L) (b : LossLog U p j book' child' x M) :
    LossLog U p j (book'++book) (child'++child) x (L++M) := by
  obtain ⟨c,h,t⟩ := a.bound
  obtain ⟨e,k,r⟩ := b.bound
  refine ⟨e+c,?_,?_⟩
  · rw [Nat.mul_add,forestLoad,mass_append_exact];exact Nat.add_le_add k h
  have eq : forestLoad (child'++child)=(fun y => forestLoad child' y+forestLoad child y) := by
    funext y;rw [forestLoad,mass_append_exact];rfl
  rw [eq,mass_add,Nat.add_mul]
  have om : omitted (L++M) (allowedAt j)=omitted L (allowedAt j)+omitted M (allowedAt j) := by
    rw [omitted,List.filter_append,weight,mass_append_exact];rfl
  rw [om];omega

theorem LossLog.finish (a : LossLog U p j book child x L)
    (np : 0<n) (scale : 10^30*b≤n) (active : p≤20*d)
    (cap : forestLoad book x≤200*p) (touch : n*U.length≤100*b*forestLoad book x)
    (cc : ∀ y,forestLoad child y≤1101*p) :
    (omitted L (allowedAt j):Rat)≤(p:Rat)/20000*(d:Rat) := by
  obtain ⟨c,h,t⟩ := a.bound
  have mx := DegreeLedger.sum_map_le U (forestLoad child) (fun _ => 1101*p) (fun y _ => cc y)
  change mass U _≤mass U (fun _ => 1101*p) at mx
  rw [mass_const,Nat.mul_comm] at mx
  have ans := lost_budget np scale active (Nat.le_trans h cap)
    (Nat.le_trans touch (Nat.mul_le_mul_left _ cap)) (Nat.le_trans t (Nat.add_le_add_left mx _))
  apply Rat.le_of_mul_le_mul_left _ (by decide : (0:Rat)<20000)
  rw [←Rat.mul_assoc,Rat.mul_comm 20000 ((p:Rat)/20000),Rat.div_mul_cancel (by decide)]
  exact_mod_cast ans

variable {T : Tree} {A B : Graph w} {old fresh : List (Fin T.order)}
    (f : PartialEmbedding T.graph A old) (g : PartialEmbedding T.graph B (fresh++old))

theorem split_bill (keep : ∀ u∈old,g.image u=f.image u) (W : List (Fin w)) (cost : Fin T.order→Nat) :
    prepay g W cost=
      ((fresh.filter (fun u => decide (g.image u∈W))).map (fun u => (g.image u,cost u)))++
        prepay f W cost := by
  unfold prepay
  rw [List.filter_append,List.map_append]
  congr 1
  have a : old.filter (fun u => decide (g.image u∈W))=old.filter (fun u => decide (f.image u∈W)) :=
    List.filter_congr (fun u h => by rw [keep u h])
  rw [a]
  apply List.map_congr_left
  intro u hm
  rw [keep u (List.mem_filter.mp hm).1]

theorem frame_loss (Q W : List (Fin w)) (sites : List (Fin T.order)) (aux : List (Fin T.order))
    (center : ∀ u∈fresh++old,g.image u∈Q→u∈sites)
    (large : ∀ u∈sites,10^50≤tipCount T u) (root : Fin T.order)
    (name : Fin w) (nq : name∈Q) (spent : List (Fin w))
    (fee : Nat) (small : fee≤101*p)
    (loss : omitted L (allowedAt j)≤(if name∈(fresh++old).map g.image then fee else 0)
      + mass spent (forestLoad (prepay g W (childFee T root aux)))) :
    LossLog spent p j (sites.map (fun u => (g.image u,tipCount T u)))
      (prepay g W (childFee T root aux)) name L := by
  by_cases occupied : name∈(fresh++old).map g.image
  · rw [ite_eq_left occupied] at loss
    obtain ⟨u,um,eq⟩ := List.mem_map.mp occupied
    have hit := center u um (eq.symm ▸ nq)
    let book := sites.map (fun u => (g.image u,tipCount T u))
    have row : (name,tipCount T u)∈book := List.mem_map.mpr ⟨u,hit,by rw [eq]⟩
    have price : tipCount T u≤forestLoad book name := by
      simpa only [forestLoad,ite_true] using one_mass book (fun r => if r.1=name then r.2 else 0) _ row
    refine ⟨1,?_,?_⟩
    · rw [Nat.mul_one]; exact Nat.le_trans (large u hit) price
    rw [Nat.one_mul];exact Nat.le_trans loss (Nat.add_le_add_right small _)
  rw [ite_eq_right occupied] at loss
  exact ⟨0,by simp,by simpa using loss⟩

end BHPT.SmallCore.Regular.Layout.SpreadMarch
