module
public import BHPT.AtomBulkFinishCatalogue

@[expose] public section

/-! # One geometric mask for the full word and every prescribed slice

Only small static exclusions are masked. In particular a dense resource
which may have been spent by the pin sampler is a *colored port*, not
an element of these exceptional sets. The mask has a unary part and a
symmetric binary part; the latter also forbids equality. Every prescribed
word that admits a legal witness therefore brings its own internal checks,
and only its cross-checks with the free variables cost any additional mass.
-/
namespace BHPT.AtomPrep
open Coins Nibble Binary BulkPattern
variable {v g c K B G : Nat}

theorem BulkPattern.plug_perm (H : BulkPattern v) {X : Trace v}
    (size : X.length=holes H) : List.Perm (plug H X) (pins H ++ X) := by
  induction H generalizing X with
  | nil =>
    have e : X=[] := List.eq_nil_of_length_eq_zero size
    rw [e]
    exact List.Perm.refl []
  | cons b H ih =>
    cases b with
    | none =>
      cases X with
      | nil => cases size
      | cons x X =>
        change List.Perm (x::plug H X) (pins H++x::X)
        exact ((ih (Nat.succ.inj size)).cons x).trans List.perm_middle.symm
    | some y =>
      change List.Perm (y::plug H X) (y::(pins H++X))
      exact (ih size).cons y

structure BulkBlock (v : Nat) where
  unary : List (Fin v)
  pair : Fin v→List (Fin v)
  flip : ∀ x y,x∈pair y→y∈pair x
  loop : ∀ x,x∈pair x

namespace BulkBlock

variable (W : BulkBlock v)

def extra : BulkForbid v := fun X => W.unary ++ X.flatMap W.pair

def bound (Y : Trace v) : BulkForbid v := fun X => W.extra (Y++X)

def pass (X : Trace v) : Bool := bulkClear W.extra X

theorem step {x : Fin v} {X : Trace v} : x∉W.extra X ↔
    x∉W.unary ∧ ∀ y∈X,x∉W.pair y := by
  simp [extra]

theorem spec (X : Trace v) :
    W.pass X=true ↔ (∀ x∈X,x∉W.unary) ∧ X.Pairwise (fun x y => x∉W.pair y) := by
  induction X with
  | nil => simp [pass,bulkClear]
  | cons x X ih =>
    change (decide (x∉W.extra X) && W.pass X)=true ↔ _
    rw [Bool.and_eq_true,decide_eq_true_eq,W.step,ih,List.pairwise_cons,List.forall_mem_cons]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,
      fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

theorem exchange {X Y : Trace v} (perm : X.Perm Y) (ok : W.pass X=true) :
    W.pass Y=true := by
  obtain ⟨one,two⟩ := (W.spec X).mp ok
  exact (W.spec Y).mpr ⟨fun x h => one x (perm.symm.subset h),
    two.perm perm (fun h m => h (W.flip _ _ m))⟩

theorem prefix_ok {X Y : Trace v} (ok : W.pass (X++Y)=true) :
    W.pass X=true := by
  obtain ⟨one,two⟩ := (W.spec _).mp ok
  exact (W.spec X).mpr ⟨fun x h => one x (List.mem_append_left _ h),
    (List.pairwise_append.mp two).1⟩

theorem append_ok {Y X : Trace v} (ok : W.pass Y=true)
    (ext : bulkClear (W.bound Y) X=true) : W.pass (Y++X)=true := by
  induction X with
  | nil => simpa using ok
  | cons x X ih =>
    rw [bulkClear,Bool.and_eq_true,decide_eq_true_eq] at ext
    apply W.exchange List.perm_middle.symm
    change (decide (x∉W.extra (Y++X)) && W.pass (Y++X))=true
    rw [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨ext.1,ih ext.2⟩

theorem width (u : W.unary.length≤B) (p : ∀ x,(W.pair x).length≤G)
    {X : Trace v} (k : X.length<K) : (W.extra X).length ≤ B + K*G := by
  rw [extra,List.length_append]
  exact Nat.add_le_add u (Nat.le_trans (flatMap_length_bound _ _ _ (fun x _ => p x))
    (Nat.mul_le_mul_right G (Nat.le_of_lt k)))

theorem full {d : Nat} {a : Fin d→Fin v} (inside : ∀ i,a i∈W.unary)
    {X : Trace v} (ok : W.pass X=true) : bulkClear (bulkFence a W.extra) X=true := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    change (decide (x∉W.extra X) && W.pass X)=true at ok
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [bulkClear,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨fun hx => ?_,ih ok.2⟩
    obtain ⟨no,ban⟩ := W.step.mp ok.1
    rcases List.mem_append.mp hx with m|e
    · rcases List.mem_append.mp m with m|m
      · exact ban x m (W.loop x)
      obtain ⟨i,_,e⟩ := List.mem_map.mp m
      exact no (e ▸ inside i)
    exact ok.1 e

end BulkBlock

namespace PinMerge

variable {P : BulkPaint v g c} {S : AtomTemplate v g} {J : BulkMenu S P}

structure BulkMenu.Static (J : BulkMenu S P) (W : BulkBlock v) : Prop where
  mask : ∀ X,J.mask X=W.pass X
  inside : ∀ i,S.anchor i∈W.unary
  injective : ∀ i k,S.anchor i=S.anchor k→i=k

namespace BulkMenu.Static

variable {W : BulkBlock v} (h : J.Static W)

include h in
theorem pass_iff {X : Trace v} (size : X.length=S.free) :
    J.legal X=true ↔ W.pass X=true := by
  simp only [legal,provisionalLegal,Bool.and_eq_true,h.mask]
  exact ⟨fun s => s.2,fun s => ⟨provisional_of_clear S W.extra h.injective size
    (W.full h.inside s),s⟩⟩

include h in
theorem pinned (C : BulkSlice J) : W.pass (pins C.shape)=true :=
  W.prefix_ok (W.exchange (plug_perm C.shape C.size) ((h.pass_iff
    ((plug_length C.shape C.size).trans C.full)).mp C.legal))

include h in
theorem slice_loss (C : BulkSlice J) (unary : W.unary.length≤B)
    (pair : ∀ x,(W.pair x).length≤G) (M ε : Rat) (ε0 : 0<ε) (rank : S.free≤K)
    (prior : ((v^S.free:Nat):Rat)*J.ideal.cap≤M)
    (room : bulkFenceMultiplier K M ε*(B+K*G)≤v) : C.uncut-C.ideal≤ε := by
  refine C.loss_under_fence (W.bound (pins C.shape)) ?_ ?_ M ε ε0 rank prior room
  · intro X size
    apply W.width unary pair
    have t := sizes C.shape
    have s := C.full
    rw [List.length_append]
    omega
  intro X size clear
  apply (h.pass_iff ((plug_length C.shape size).trans C.full)).mpr
  exact W.exchange (plug_perm C.shape size).symm (W.append_ok (h.pinned C) clear)

include h in
theorem full_pass (X : Trace v) (ok : bulkClear (bulkFence S.anchor W.extra) X=true) :
    J.mask X=true := by
  rw [h.mask]
  induction X with
  | nil => rfl
  | cons x X ih =>
    rw [bulkClear,Bool.and_eq_true,decide_eq_true_eq] at ok
    change (decide (x∉W.extra X) && W.pass X)=true
    rw [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun m => ok.1 (List.mem_append_right _ m),ih ok.2⟩

end BulkMenu.Static
end PinMerge
end BHPT.AtomPrep
