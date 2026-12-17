module
public import BHPT.PathCaseACanonicalBoard
public import BHPT.PathCaseAPrePinChoice

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary Decomp PinMerge AtomDecomposition.Expansion PathCase
variable {g K w l b c d m r : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder b)) {J₀ : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans J₀) (high : 2≤baseCut w K (hostOrder b)) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed (hostOrder b))
    {R : (S.trim C high ok).body.Expansion} (clean : R.clean (S.flagged C high ok))
variable {α p ρ δ e ε μ : Rat} {Paint : BulkPaint (hostOrder b) g c}
    {ink : BulkInk c} {H : List (HubPlacement (hostOrder b) g)}
    {limit : Fin g→Nat} {N : Nat}
    (cost : (S.trim C high ok).body.Costed w N limit)
    (A : SparsePalette (hostOrder b) g)
    (law : Fin (S.trim C high ok).body.jobs.length→EdgeLaw (hostOrder b))
    (trials : ∀ a,TrialBounds (law a) p) (ρ0 : 0<ρ) (ρ1 : ρ≤1)
    (supply : ∀ L : SparsePalette (hostOrder b) g,InkSupply Paint ink (L.ground H r) ρ)
    (hcap : ∀ x,(rosterIncidence H x).length≤d)
    (thin : ∀ x,(A.forbidden x).length≤d)
    (α1 : 1≤α) (rate : (hostOrder b:Rat)*p≤α)
    (cap : ∀ x,(rosterIncidence H x).length≤m)

private theorem board_order_pos (b : Nat) : 0<hostOrder b := by unfold hostOrder; omega
local notation "vpos" => (board_order_pos b)
local notation "Lines" => (S.canonical_path_lines C high ok clean vpos A law trials ρ0 supply hcap thin)
local notation "Cat" => (pathCatalogue Lines α1 rate cap ρ0 ρ1)
variable (good : ∀ a,S.PathKeyAdmissible C high ok (R:=R) (H:=H) (r:=r)
    (by unfold hostOrder; omega) (S.realized_path_key C high ok (R:=R) I.label a))

local notation "Cell" => (fun a=>S.canonical_path_cell C high ok vpos A law trials ρ0 supply I.label a (good a))
local notation "Shape" => (fun a=>S.canonical_path_cell_root C high ok vpos A law trials ρ0 supply I.label a (good a))
local notation "Ground" => (fun a=>S.canonical_path_cell_ground C high ok vpos A law trials ρ0 supply I.label a (good a))

variable (st : BulkStatus (hostOrder b) g) (σ : BulkTape (hostOrder b) g c)
    (win : BulkWindow (pathCatalogue
      (S.canonical_path_lines C high ok clean (by unfold hostOrder; omega) A law trials ρ0 supply hcap thin)
      α1 rate cap ρ0 ρ1) st σ δ e ε μ)


local notation "Board" => (S.canonical_path_board C high ok I clean cost A law trials ρ0 ρ1 supply hcap thin α1 rate cap good st σ win)

omit cost α1 rate cap ρ1 hcap thin st σ win in
theorem canonical_path_source (a : Fin (S.trim C high ok).body.jobs.length) : 
    (Cell a).source=law a := by
  let key := S.realized_path_key C high ok (R:=R) I.label a
  let Src := S.path_key_template C high ok (R:=R) vpos key
  have h (Q : AtomTemplate (hostOrder b) g) (eq : Src=Q) :
      ((eq ▸ S.path_key_cell C high ok vpos A law trials ρ0 supply key (good a)) :
        BulkLocal Q Paint ink (rosterHome H) r p ρ).source = law a := by
    subst Q
    rfl
  exact h _ _

theorem canonical_path_seed :
    (Board).seed = (⟨Paint,ink,st,σ,H,r,A,p,law,trials⟩ : BulkSeed R (hostOrder b) c) := by
  have k : (fun a => (Cell a).source)=law := funext
    (S.canonical_path_source C high ok I A law trials ρ0 supply good)
  have aux (f : Fin (S.trim C high ok).body.jobs.length→EdgeLaw (hostOrder b)) 
      (h : f=law) (t : ∀ a,TrialBounds (f a) p) :
      (⟨Paint,ink,st,σ,H,r,A,p,f,t⟩ : BulkSeed R (hostOrder b) c)=
      ⟨Paint,ink,st,σ,H,r,A,p,law,trials⟩ := by
    subst f
    have q : t=trials := funext (fun a=>by cases t a; cases trials a; rfl)
    rw [q]
  exact aux _ k _

end BHPT.AtomPrep.Parity.Program
