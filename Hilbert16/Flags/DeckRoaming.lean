module

public import Hilbert16.Flags.DeckDrifting
public import Hilbert16.Flags.DeckOrigin
public import Hilbert16.Flags.MasterPath

@[expose] public section

/-! The common background gives a moving family of genuine
test domains, including their holomorphic sides and phase proxies. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B

variable {M : ℝ} 
local notation "X" => D.sample bg B
local notation "R" => D.stage bg B
local notation "V" => D.shift bg
local notation "b" => (fun ε t => background bg (V ε t))
local notation "b₀" => (background bg D.seed)

open CauchyGreen
variable {W R₀ : ℝ}
local notation "F" => (D.pilot B y)
local notation "μ" => (Pilot.points (D.pilot B y) W)
variable [l.NeBot] (H : D.Data bg y M A B p d k)
lemma late.along {u : β→ℝ} (h : ∀ᶠ x in m,-B ≤ u x) :
    Tendsto (fun x => (x,(u x:ℂ))) m Ω := late.arrives tendsto_id h tendsto_const_nhds

include H

variable {U q : ℝ} (hR : R₀+2 ≤ B) (hq : 2 ≤ q) (hU : q < U) (hu : U < p)
include hR hq hU hu

lemma Data.domains {N : ℕ} (hn : U+1 < (N:ℝ)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,∃ T : L.Dynamic (D.a x) (b ε 0 x) A R₀ U q 0,T.M = M ∧ T.N = N := by
  let W := max 2 (extent M+1)
  have hw : 2 ≤ W := le_max_left _ _
  have hR' : R₀+1+1 ≤ B := by linarith
  filter_upwards [H.drifting hR' hw,H.thin hR' hw (hq.trans hU.le) hu] with ε hd he
  obtain ⟨K,_,hd⟩ := hd
  obtain ⟨C,hC,h₀⟩ := ((eventually_ge_atTop 0).and (H.fixed.master R₀ K H.ample le_rfl hq hU le_rfl hn)).exists
  filter_upwards [hd,he C hC,D.far.eventually h₀] with x hd he ht
  exact ht _ hd.1 hd.2 he

omit hq hU hu in
lemma Data.growth (a : β→ℝ) (ha : ∀ x,-R₀ < a x) : ∀ᶠ ε in 𝓝[>] (0:ℝ),
    (∀ i,Tendsto (fun x => L.realPath (D.a x) (b ε 0 x) i (a x)) m atTop) ∧
    (∀ i j,j < i → Tendsto (fun x => L.realPath (D.a x) (b ε 0 x) i (a x)-L.realPath (D.a x) (b ε 0 x) j (a x)) m atTop) := by
  have ht := late.along (m:=m) (B:=B) (.of_forall fun x => by linarith [ha x] : ∀ᶠ x in m,-B ≤ a x)
  filter_upwards [H.master_sample] with ε hh
  obtain ⟨S⟩ := hh.1.attains H.analytic H.symmetry
  refine ⟨fun i => (S.ray_grows i).comp ht,fun i j hj => ?_⟩
  obtain ⟨K,hK⟩ := S.control B
  have hg : Tendsto (fun x => (R ε 0).rayValue i x - (R ε 0).rayValue j x) Ω atTop := by
    refine tendsto_atTop.mpr fun C => ?_
    have ha := L.packets_iff.mp ((((L.forward_smooth B K).rates i).gaps j hj).grows.eventually_ge_atTop C)
    filter_upwards [(D.far.comp late.far).eventually ha,hK,(R ε 0).lower,S.matchAt] with x ha hb hu he
    rw [TargetFamily.rayValue,TargetFamily.rayValue,← he.1.ray,← he.1.ray]
    exact ha _ hb _ hu
  exact hg.comp ht

theorem Data.roaming [m.NeBot] (a : β→ℝ) (ha : ∀ x,-R₀ < a x) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ T : L.Roaming m A R₀ U q 0,T.M = M ∧ T.d = a ∧ D.At bg ε T := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (U+1)
  filter_upwards [H.domains hR hq hU hu hN,H.growth hR a ha] with ε hg hu
  let good := fun x => ∃ T : L.Dynamic (D.a x) (b ε 0 x) A R₀ U q 0,T.M = M ∧ T.N = N
  obtain ⟨v,hv⟩ := hg.exists
  let π := fun x => if good x then x else v
  have hπ : ∀ᶠ x in m,π x = x := hg.mono fun _ h => ite_eq_left h
  have hs (x) : good (π x) := by
    by_cases hx : good x
    · rwa [show π x = x from ite_eq_left hx]
    rwa [show π x = v from ite_eq_right hx]
  choose S hM hN using hs
  let T : L.Roaming m A R₀ U q 0 := {
    a := D.a ∘ π
    «b» := b ε 0 ∘ π
    D := S
    M := M
    N := N
    common := fun x => ⟨hM x,hN x⟩
    d := a
    start := ha
    large := fun i => (hu.1 i).congr' (hπ.mono fun x hx => by simp only [comp_apply,hx])
    gaps := fun i j hj => (hu.2 i j hj).congr' (hπ.mono fun x hx => by simp only [comp_apply,hx,Pi.sub_apply]) }
  exact ⟨T,rfl,rfl,hπ.mono fun _ hx => ⟨congrArg D.a hx,congrArg (b ε 0) hx⟩⟩

end Deck
end Hilbert16.Flags.Layout



