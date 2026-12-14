module

public import Hilbert16.Flags.DeckRestore
public import Hilbert16.Flags.ActiveSite

@[expose] public section

/-! A single reached family on a wider active zone attains all
narrower tests for the raw row. This keeps the quantifier on
the freezing threshold uniform over jet orders. -/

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

local notation "e" => D.active bg B i A p
local notation "g" => D.raw bg i
open Response
variable [l.NeBot] (H : D.Data bg y M A B p d k)
include H

lemma Data.attests : ∃ (s : Filter (β × ℂ)) (W : L.TargetFamily s B (Y:=ι→ℂ)),
    W.Sampling bg y d ∧ W.place=Prod.snd ∧ W.point =ᶠ[s] g ∧
    ∀ η>0,∀ᶠ δ in 𝓝[>] (0:ℝ),e δ ≤ W.part A (p+1) i η := by
  obtain ⟨ε,he,hs,hr⟩ := ((TestPath.small_parameters one_pos).and
    ((H.rows.echo_sample (i:=i) H.analytic H.draft).and (H.rows.echo_same (i:=i)))).exists
  have ht : Tendsto id (e ε) Ω := tendsto_id.mono_left TargetFamily.part_le
  let Z := (D.echo bg B i).reindex ht
  obtain ⟨S⟩ := (H.draft.sampling.reindex ht).attains H.analytic H.symmetry
  refine ⟨e ε,Z,hs.1,rfl,hr.mono fun _ hh => hh.2,fun η hη => ?_⟩
  filter_upwards [TestPath.small_parameters (lt_min he.1 (half_pos hη))] with δ hd
  have hc := (X).part_mono (A:=A) (p:=p) (i:=i) (hd.2.trans (min_le_left _ _))
  have hu : Tendsto id (e δ) (e ε) := tendsto_id.mono_left hc
  refine le_inf hc (le_principal_iff.mpr ?_)
  exact (hs.2.reindex hu).active (S.reindex hu) (H.fixed.pos.le.trans H.ample) H.low (lt_add_one _)
    (by linarith [H.room] : p ≤ (d:ℝ)) hd.1.le ((hd.2.trans (min_le_right _ _)).trans_lt (half_lt_self hη))
      (TargetFamily.part_here («P»:=X))

theorem Data.site : ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ Z : Site L i g Prod.snd (e δ),Active Z bg (lift y) := by
  obtain ⟨s,W,⟨Q,C,hr,hq⟩,ht,hx,he⟩ := H.attests (i:=i)
  obtain ⟨Z,hZ⟩ := active_site H.analytic H.symmetry H.fixed H.ample hq hr (by linarith [H.low] : 2 ≤ p+1)
    i ⟨one_pos,le_rfl⟩
  filter_upwards [he 1 one_pos] with δ hd
  have hx := hx.filter_mono (hd.trans TargetFamily.part_le)
  have hc : Response.cost i W.point W.place =ᶠ[e δ] Response.cost i g Prod.snd := by
    filter_upwards [hx] with x hx
    rw [Response.cost,Response.cost,hx,ht]
  have G : Site L i g Prod.snd (e δ) := by
    refine ⟨(Z.large.mono_left hd).congr' hc,fun C => ?_⟩
    filter_upwards [(Z.cover C).filter_mono hd,hx] with x hy hx
    rwa [hx,ht] at hy
  refine ⟨G,?_,fun j hj => ?_,(hZ.base.mono_left hd).congr' (hx.fun_comp Prod.snd),H.analytic⟩
  · filter_upwards [hZ.exacts.filter_mono hd,hx] with x he hx
    rwa [hx] at he
  obtain ⟨C,hC⟩ := hZ.scales j hj
  refine ⟨C,?_⟩
  filter_upwards [hC.filter_mono hd,hx,hc] with x he hx hd
  change ‖(W.point x).1 j‖ ≤ Real.exp (C*Response.cost i W.point W.place x) at he
  rwa [hd,hx] at he

lemma Data.freezes {F : Point n (ι→ℂ) → ℂ} {U : RowFormula n (ι→ℂ)}
    (hs : L.RowFreezes bg y A i F U) : ∀ᶠ δ in 𝓝[>] (0:ℝ),samples L i g Prod.snd bg F U (e δ) := by
  obtain ⟨s,W,⟨Q,C,hr,hq⟩,ht,hx,he⟩ := H.attests (i:=i)
  obtain ⟨η,hη,hs⟩ := ((TestPath.small_parameters one_pos).and (hs W hq hr (by linarith [H.low] : 2 ≤ p+1))).exists
  filter_upwards [he η hη.1] with δ hd N
  obtain ⟨r,hr,C,hC⟩ := hs N
  refine ⟨r,hr,C,?_⟩
  filter_upwards [hC.filter_mono hd,hx.filter_mono (hd.trans TargetFamily.part_le)] with x he hx
  rwa [ht,hx] at he

end Deck
end Hilbert16.Flags.Layout

