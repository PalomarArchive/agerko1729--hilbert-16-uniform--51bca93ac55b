module

public import Hilbert16.Flags.DeckInner
public import Hilbert16.Flags.DeckSummit

@[expose] public section

/-! At a higher saturated gate the master equals the raw row.
At a transition the entire blend is paid for by the junction.
At the current gate the cutoff comparison suffices. -/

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

variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
local notation "ℛ" => Moving.points T 0 (Moving.zone T i)

local notation "C" => D.channel bg i T
local notation "t" => (Fin.val i+1)
local notation "g" => D.actual bg ε t

variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)

variable {j : Fin (n+1)}
local notation "χ" => D.gates bg ε
local notation "W" => (fun j => D.shift bg ε (Fin.val j+1))

open CauchyGreen
variable (K : D.Charges bg A B p ε) (c : ι)
local notation "F" => component (W i) c
local notation "S" => D.Summit bg A B p ε i j
local notation "J" => D.raw bg j
local notation "A₀" => (D.actual bg ε 0)
local notation "E" => (fun x : β × ℂ => dbar (F (Prod.fst x)) (Prod.snd x))
local notation "U₀" => (Prod.snd ∘ g)

omit [l.NeBot] [m.NeBot] [Fintype ι] in
lemma norm_dbar_le_defect (f : ℂ → ℂ) (z : ℂ) : ‖dbar f z‖ ≤ defectSize 1 f z := by
  rw [defectSize_one]
  exact val_le_jetNorm _ _

omit [l.NeBot] [Fintype ι] in
lemma cheaper {r s : ℝ} (he : ε ∈ Ioc (0:ℝ) 1) (hr : s ≤ r) :
    ∀ᶠ x in ℛ,∀ v,T.LocalCost i ε r x v → T.LocalCost i ε s x v := by
  filter_upwards [T.cost i 0 (T.zone i) he one_pos (show (0:ℝ) ≤ 0 from le_rfl)] with x hx v hv
  rcases hv with hv|⟨w,hw,hv⟩
  · exact .inl hv
  exact .inr ⟨w,hw,hv.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (hx _ hw).1.le))⟩

include h hR H G K
lemma Bounds.at_summit : ∃ r>0,∀ᶠ x in ℛ,S x → T.LocalCost i (ε/8) r x (E x) := by
  obtain ⟨s,hs,hd⟩ := K.defect j c
  have hz := h.late (i:=i) hR
  have hd := (eventually_inf_principal.mp hd).filter_mono hz
  have hh := (eventually_inf_principal.mp (G.inner (j:=j) (i:=i) h hR H K.half))
  have h₀ : ε/8 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [G.small.1],by linarith [K.half]⟩
  have hraw (x : β × ℂ) (he : W i x.1 =ᶠ[𝓝 x.2] D.row j x.1) :
      ‖E x‖ ≤ defectSize 2 (component (D.row j) c x.1) x.2 := by
    have he' : F x.1 =ᶠ[𝓝 x.2] component (D.row j) c x.1 := he.fun_comp (fun v => v c)
    exact ((norm_dbar_le_defect _ _).trans_eq (defectSize_congr he' _)).trans (less_defect _ _)
  by_cases hij : i = j
  · subst j
    refine ⟨s/8,by positivity,?_⟩
    filter_upwards [hd,T.here 0 (T.zone i),G.cover h hR H (i:=i) U₀] with x hd hx hc he
    rcases he.2 with he'|he'
    swap
    · exact (lt_irrefl _ he'.1).elim
    have hv : g x = D.raw bg i x := congrArg (fun v => L.jointPoint bg (D.a x.1) (x.2,v)) he'.2.eq_of_nhds
    rw [hv] at hc
    exact local_cutoff (hraw x he'.2) (hc.jet le_rfl hs.le (hd he.1)) le_rfl hx.1 (fun hh => (lt_irrefl _ hh).elim)
  by_cases hj : i < j
  swap
  · exact ⟨1,one_pos,.of_forall fun _ hx => (hx.2.elim (fun h => hij h.1) (fun h => hj h.1)).elim⟩
  obtain ⟨r,hr,hb⟩ := K.belt j c ((Fin.zero_le _).trans_lt hj).ne'
  let v := min s (r/2)
  refine ⟨v,lt_min hs (half_pos hr),?_⟩
  filter_upwards [hd,hh,(eventually_inf_principal.mp hb).filter_mono hz,h.master (i:=i) (B:=B) U₀,
    cheaper (T:=T) (i:=i) h₀ (show v ≤ s from min_le_left _ _),
    cheaper (T:=T) (i:=i) h₀ (show v ≤ r/2 from min_le_right _ _)] with x hd hh hb hm hs' hr' he
  obtain hw|⟨_,hχ,hw⟩ := he.2
  · exact (hij hw.1).elim
  have hh := hh hχ
  obtain ⟨ht,hv⟩|⟨ht,hv⟩ := hw
  · have hy : (R ε 0).point x = J x := by
      rw [stage,scene_point,point,hv];rfl
    rw [hy] at hm
    exact hs' _ (local_cutoff (hraw x ht) (damped_coords (hd he.1) hm) hj.le hh.1 (fun _ => hh.2.1))
  apply hr'
  refine .inr ⟨_,.junction j hj ((T.D x.1).zone_sector _ hh.1) (hh.2.2.1 ht),?_⟩
  have he := (norm_dbar_le_defect _ _).trans_eq (defectSize_congr (hv c) 1)
  refine (he.trans (hb ⟨hχ,ht⟩)).trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left hh.2.2.2 hr.le]

theorem Bounds.costs : T.Costs i 0 (T.zone i) (Moving.delta (fun x => (g x).2 c)) := by
  have h₀ : ε/8 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [G.small.1],by linarith [K.half]⟩
  have ht (j : Fin (n+1)) : ∀ᶠ s in 𝓝[>] (0:ℝ),∀ᶠ x in ℛ,
      D.Summit bg A B p ε i j x → T.LocalCost i (ε/8) s x (E x) := by
    obtain ⟨r,hr,ht⟩ := G.at_summit h hR H K c (i:=i) (j:=j)
    filter_upwards [TestPath.small_parameters hr] with s hs
    filter_upwards [ht,cheaper (T:=T) (i:=i) h₀ hs.2] with x ht hc hx
    exact hc _ (ht hx)
  obtain ⟨r,hr,hc⟩ := ((TestPath.small_parameters one_pos).and (eventually_all.mpr ht)).exists
  refine ⟨ε/8,h₀,r,hr.1,?_⟩
  filter_upwards [eventually_all.mpr hc,zone.here.filter_mono (G.zone h hR (i:=i)),
    (H.draft.tapers H.analytic H.symmetry H.rows H.fixed H.ample H.low G.small).filter_mono (h.late (i:=i) hR)]
    with x hc hz ht
  obtain ⟨j,hj⟩ := summit ht hz
  exact hc j hj

end Deck
end Hilbert16.Flags.Layout

