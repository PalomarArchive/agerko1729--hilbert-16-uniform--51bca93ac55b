module

public import Hilbert16.Flags.RegisterSpeed

@[expose] public section

/-! Update ordinary directions after imposing a simple
scalar equation. Each direction uses the slope
computed at its own stage. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ

open scoped Classical
namespace GraphTangent
variable (L bg) (T V : GraphTangent n ι) (D : Tree n (ι→ℂ) (n+1))
    {C R : L.Register bg y} {J K : Set (ι→ℂ)} {q : ℕ}
def partialRow (q : ℕ) := T.sense L bg q (D.centralBranch q).root
def partialTip := T.atTip D.centerValue

structure Slopes (C : L.Register bg y) (J : Set (ι→ℂ)) : Prop where
  tip : AnalyticOnNhd ℂ (T.partialTip D) J
  row : ∀ q ≤ n+1,T.partialRow L bg D q ∈ C.panel.uncharged J q

structure UnitSlopes (C : L.Register bg y) (J : Set (ι→ℂ)) : Prop where
  tip : ∀ y ∈ J,T.partialTip D y ≠ 0
  row : ∀ q ≤ n+1,(T.partialRow L bg D q)⁻¹ ∈ C.panel.uncharged J q

def constrain : GraphTangent n ι where
  tip := fun y => T.tip y - (T.partialTip D y * (V.partialTip D y)⁻¹) • V.tip y
  row := fun q j => T.row q j - (T.partialRow L bg D (q+1) * (V.partialRow L bg D (q+1))⁻¹) * V.row q j

variable {T V D L bg}

theorem Regular.constrain (ht : T.Regular L bg C J) (hv : V.Regular L bg C J)
    (hs : T.Slopes L bg D C J) (hr : V.Slopes L bg D C J) (hi : V.UnitSlopes L bg D C J)
    (hk : K ⊆ J) (hx : ∀ q ≤ n+1,C.panel.Transports R.panel J K q) :
    (T.constrain L bg V D).Regular L bg R K := by
  refine ⟨fun z hz => ?_,fun q hq j => ?_⟩
  · have hy := hk hz
    exact (ht.1 z hy).sub (((hs.tip z hy).mul ((hr.tip z hy).inv (hi.tip z hy))).smul (hv.1 z hy))
  have hb : q+1 ≤ n+1 := by omega
  let A := C.panel.uncharged J (q+1)
  exact (hx _ hb).uncharged (A.sub_mem (ht.2 q hq j)
    (A.mul_mem (A.mul_mem (hs.row _ hb) (hi.row _ hb)) (hv.2 q hq j)))

theorem carry (h : ∀ q ≤ n+1,C.panel.Differentiates J (V.sense L bg) V.atTip q)
    (hd : C.panel.Fits J D) (hc : D.Clean) (hi : V.UnitSlopes L bg D C J) (hk : K ⊆ J)
    (hu : ∀ i,R.active i ⊆ C.active i)
    (hp : ∀ s ≤ n,∀ p ∈ R.edge s,∃ a : C.panel.Trial J s (V.sense L bg) p,a.simple (D.centralBranch (s+1))) :
    ∀ q ≤ n+1,C.panel.Transports R.panel J K q := by
  intro q hq
  refine Panels.carry hk (fun _ _ => C.mono hu) fun s hs => ?_
  have ht : s+1 ≤ n+1 := by omega
  have hx : s ≤ n+1 := by omega
  refine Panels.interface_of_trials (U:=D.centralBranch (s+1)) (h s hx) (Tree.branch_fits hd ht)
    (hc.branch ht) ?_ (hp s (by omega))
  rw [D.centralBranch_next ht]
  obtain ⟨E,hX,_,he⟩ := hi.row s hx
  exact ⟨E,hX,he⟩
end GraphTangent
end Hilbert16.Flags.Layout
