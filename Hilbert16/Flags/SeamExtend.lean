module

public import Hilbert16.Flags.SeamGraph

@[expose] public section

/-! Adding one analytic implicit variable gives a graph of
the whole system in the horizontal domain. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}

local notation "F" => field L bg g D
local notation "r" => root v F
local notation "s" => next v F
local notation "h₀" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D

theorem Chart.step (hb : Branch (jointTrial v (F a)) w c (r a))
    (hh : Chart L bg P g a (s a w)) : Chart L bg P₁ h₀ a w := by
  let b := g a (s a w)
  have ht : AnalyticAt ℂ (s a) w := (move_analytic _).comp (analyticAt_id.prod hb.analytic)
  have hu : ∀ᶠ x in 𝓝 w,Solved L bg P₁ a x (h₀ a x) := by
    filter_upwards [ht.continuousAt.tendsto.eventually hh.near,hb.zero] with x hp hv
    refine Solved.step (t:=r a x) hp ?_
    simpa only [jointTrial,field,onState,comp_apply,displace_fst,inheritState,next] using hv
  have hv := hu.self_of_nhds
  obtain ⟨A,hA⟩ := P.offset_split (lift v) D
  let d : E × Y → Y := fun p => (p.2-p.1.2)-(b-w.2)
  let t : E × Y → ℂ := fun p => r a w + A (d p)
  have hk : Tendsto (fun p : E × Y => (p.1,t p)) (𝓝 (w,b)) (𝓝 (w,r a w)) := by
    have hs : Continuous (fun p : E × Y => (p.1,t p)) := by unfold t d;fun_prop
    simpa [d,t] using hs.tendsto (w,b)
  have hn : Tendsto (fun p : E × Y => (displace v (p.1,t p),p.2)) (𝓝 (w,b)) (𝓝 (s a w,b)) :=
    ((move_analytic _).continuousAt.tendsto.comp hk).prodMk_nhds continuousAt_snd
  have hj := hb.unique
  rw [←hb.value] at hj
  refine ⟨hh.analytic.comp ht,?_⟩
  filter_upwards [continuousAt_fst.tendsto.eventually hu,hk.eventually hj,hn.eventually hh.graph] with p hp he hq
  refine ⟨fun h => ?_,fun hf => hf.symm ▸ hp⟩
  have hm := hA (d p) (Profile.offset_sub h.1 hv.1)
  have hu : Solved L bg P a (displace v (p.1,t p)) p.2 := by
    rw [Solved,displace_fst,displace_snd]
    refine ⟨?_,h.2.1⟩
    convert Profile.offset_add hh.here.1 hm using 1
    change p.2-(p.1.2+t p • lift v) = (b-(w.2+r a w • lift v))+(d p-A (d p) • lift v)
    dsimp only [t,d]
    rw [add_smul];abel
  have hw : p.2=g a (displace v (p.1,t p)) := hq.mp hu
  have hz : jointTrial v (F a) (p.1,t p)=0 := by
    simp only [jointTrial,field,onState,comp_apply,displace_fst,←hw]
    simpa only [Tree.centralBranch_self] using h.2.2
  have hc : r a p.1=t p := he.mp hz
  rwa [←hc] at hw

def Charts (e : Filter (α × ℝ)) (y : ι→ℝ) (L : Layout f l n)
    (bg : Fin (n+1)→Y→ℂ) (P : Profile n ι) (g : α→E→Y) :=
  ∀ᶠ x in e ×ˢ 𝓝 y,Chart L bg P g x.1.1 (enter (parameter x))

lemma Charts.step (h : Charts e y L bg P g) (hf : Pivot e y v F c) : Charts e y L bg P₁ h₀ := by
  filter_upwards [hf.branch.2.1,hf.fixed,hf.forward.eventually h] with x hx he hg
  exact Chart.step hx.1 (he.symm ▸ hg)

end Hilbert16.Flags.RealProfile


