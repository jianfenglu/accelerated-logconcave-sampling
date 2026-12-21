import ColdStartV13.VisitImpulseLocalClockIntegrandGrowth
import ColdStartV13.VisitImpulseTestIntegrability
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Exact signed Fubini for the genuine local integrand on a fixed
full-tape measure. Only original score/current/tape second moments are
used for this qualitative prerequisite; its price comes after the IBP. -/
namespace ColdStartV13.VisitImpulseLocalClockRawFubini
open Set MeasureTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitImpulseLocalClockIntegrandForm ColdStartV13.VisitImpulseLocalClockIntegrandGrowth
noncomputable section
variable {d:ℕ} {A:Type*} [MeasurableSpace A]
local notation "E"=>V (Fin d)
local notation "Z"=>E×E
local notation "Y"=>E×Z

theorem dominated (ρ:Measure A) [IsFiniteMeasure ρ] (u:ℝ)
    (F:A×ℝ→ℝ) (hF:AEStronglyMeasurable F (ρ.prod (volume.restrict (Ioc (0:ℝ) u))))
    (G:A→ℝ) (hG:Integrable G ρ)
    (hBound:∀y:A×ℝ,y.2∈Ioc (0:ℝ) u→‖F y‖≤G y.1):
    Integrable F (ρ.prod (volume.restrict (Ioc (0:ℝ) u))) :=by
  let ν:=volume.restrict (Ioc (0:ℝ) u)
  let : IsFiniteMeasure ν:=by
    refine ⟨?_⟩
    change (volume.restrict (Ioc (0:ℝ) u)) univ < ⊤
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hT:∀ᵐ z:(A×ℝ) ∂ρ.prod ν,z.2∈Ioc (0:ℝ) u:=by
    have hm:MeasurableSet {q:A×ℝ|q.2∈Ioc (0:ℝ) u}:=measurable_snd measurableSet_Ioc
    exact (Measure.ae_prod_iff_ae_ae hm).mpr (ae_of_all _ (fun _=>ae_restrict_mem measurableSet_Ioc))
  have hG':Integrable (fun z:A×ℝ=>G z.1) (ρ.prod ν):=hG.comp_fst ν
  exact hG'.mono' hF (hT.mono hBound)

theorem premeas (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (ρ:Measure A) (ν:Measure ℝ) [SFinite ν]
    (XW:A→Y) (S:A→E) (J:A→Z)
    (hX:AEStronglyMeasurable XW ρ) (hS:AEStronglyMeasurable S ρ) (hJ:AEStronglyMeasurable J ρ):
    AEStronglyMeasurable (fun q:A×ℝ=>inner ℝ (S q.1) (raw C hr hr1 (XW q.1).1 q.2 (XW q.1).2 (J q.1)))
      (ρ.prod ν) :=by
  let T:=ℝ×Y
  let B:A×ℝ→T×Z:=fun q=>((q.2,XW q.1),J q.1)
  have hX':AEStronglyMeasurable (fun q:A×ℝ=>(q.2,XW q.1)) (ρ.prod ν):=
    measurable_snd.aestronglyMeasurable.prodMk hX.comp_fst
  have hB:AEStronglyMeasurable B (ρ.prod ν):=hX'.prodMk hJ.comp_fst
  let D:T×Z→E:=fun b=>raw C hr hr1 b.1.2.1 b.1.1 b.1.2.2 b.2
  have hD:Continuous D:=continuous C hr hr1
  have hF:AEStronglyMeasurable (D ∘ B) (ρ.prod ν):=hD.comp_aestronglyMeasurable hB
  exact hS.comp_fst.inner hF

theorem actual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (ρ:Measure A) [IsFiniteMeasure ρ]
    (XW:A→Y) (S:A→E) (J:A→Z) (hX:MemLp XW 2 ρ) (hS:MemLp S 2 ρ) (hJ:MemLp J 2 ρ)
    (u:ℝ) (hu:u≤1):
    let F:=fun y t=>inner ℝ (S y) (raw C hr hr1 (XW y).1 t (XW y).2 (J y))
    Integrable (Function.uncurry F) (ρ.prod (volume.restrict (Ioc (0:ℝ) u))) :=by
  intro F
  obtain ⟨K,hK,hraw⟩:=degree_growth C hr hr1
  let D:=fun y=>K*(1+‖XW y‖+‖J y‖)
  have hD:MemLp D 2 ρ:=(((memLp_const (1:ℝ)).add hX.norm).add hJ.norm).const_smul K
  let G:=fun y=>‖S y‖*D y
  have hG:Integrable G ρ:=by
    simpa only [Real.inner_apply,G,mul_comm] using VisitImpulseTestIntegrability.pair hS.norm hD
  have hFm:AEStronglyMeasurable (Function.uncurry F) (ρ.prod (volume.restrict (Ioc (0:ℝ) u))):=
    premeas C hr hr1 ρ _ XW S J hX.aestronglyMeasurable hS.aestronglyMeasurable hJ.aestronglyMeasurable
  apply dominated ρ u (Function.uncurry F) hFm G hG
  intro y hy
  calc
    ‖Function.uncurry F y‖≤‖S y.1‖*‖raw C hr hr1 (XW y.1).1 y.2 (XW y.1).2 (J y.1)‖:=
      abs_real_inner_le_norm _ _
    _≤G y.1:=mul_le_mul_of_nonneg_left (hraw y.2 ⟨hy.1.le,hy.2.trans hu⟩ _ _ _) (norm_nonneg _)

end
end ColdStartV13.VisitImpulseLocalClockRawFubini
#print axioms ColdStartV13.VisitImpulseLocalClockRawFubini.dominated
#print axioms ColdStartV13.VisitImpulseLocalClockRawFubini.premeas
#print axioms ColdStartV13.VisitImpulseLocalClockRawFubini.actual
