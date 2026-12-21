import ColdStartV13.V0806SignedAmbientJets
import ColdStartV13.VisitMovingInitialInverseJet
import ColdStartV13.VisitFullArrayChart
import ColdStartV13.VisitFreshInitialPricing

/-! The continuous initial momentum chart with the actual native reading
at all times, including the endpoint zero, where position alone cannot
identify the chart. The physical root occupies exactly one array slot. -/
namespace ColdStartV13.V0806InitialAmbientJets
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitTriangularTrace (Tape extend extend_jets)
open ColdStartV13.VisitRootMomentumInverse (actual_initial_momentum_diffeomorphism_three initialMomentumAt)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitSparePhysical (basis basis_unit)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0806SignedAmbientJets (Support TransposeSupport adjoint_read)
open scoped NNReal
noncomputable section

variable {d m h : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => X×A

def FirstPrice (D : Data d) (E : S≃S) : Prop :=
  ∀ y, ‖fderiv ℝ (fun w : S=>(E w).2-w.2) y‖≤(3/2)*D.a ∧
    ‖fderiv ℝ (fun w : S=>(E.symm w).2-w.2) y‖≤(3/2)*D.a

private theorem price_lift (D : Data d) (k : Fin m) (f : X→X→X)
    (hf : ∀ x z x' z', ‖(f x z-z)-(f x' z'-z')‖≤D.a*(‖x-x'‖+(1/2)*‖z-z'‖))
    (y : S) :
    let R := lift (d:=d) (basis k)
    ‖fderiv ℝ (fun w : S=>R (f w.1 (R.adjoint w.2)-R.adjoint w.2)) y‖≤(3/2)*D.a := by
  intro R
  let B : NNReal := ⟨(3/2)*D.a,by positivity [D.pars.1]⟩
  have hR := R.norm_map_iff_adjoint_comp_self.mpr (lift_isometry _ (basis_unit k))
  have hAd : ‖R.adjoint‖≤1 := by
    rw [adjoint.norm_map]
    apply R.opNorm_le_bound zero_le_one
    intro v
    rw [hR,one_mul]
  have hL : LipschitzWith B (fun w : S=>R (f w.1 (R.adjoint w.2)-R.adjoint w.2)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [dist_eq_norm,dist_eq_norm,←map_sub,hR]
    have h : ‖R.adjoint x.2-R.adjoint z.2‖≤‖x-z‖ := by
      rw [←map_sub]
      exact ((R.adjoint.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hAd)).trans
        (norm_snd_le (x-z))
    have hx : ‖x.1-z.1‖≤‖x-z‖ := norm_fst_le (x-z)
    refine (hf x.1 (R.adjoint x.2) z.1 (R.adjoint z.2)).trans ?_
    change D.a*(‖x.1-z.1‖+(1/2)*‖R.adjoint x.2-R.adjoint z.2‖)≤((3/2)*D.a)*‖x-z‖
    have hh : ‖x.1-z.1‖+(1/2)*‖R.adjoint x.2-R.adjoint z.2‖≤(3/2)*‖x-z‖ :=
      by linarith only [hx,h]
    exact (mul_le_mul_of_nonneg_left hh D.pars.1.le).trans_eq (by ring)
  exact norm_fderiv_le_of_lipschitz ℝ hL

theorem actual (D : Data d) (k : Fin m) {t : ℝ} (ht : t∈Icc 0 (1/2)) :
    let r : Slots m 0 := .root k
    let hr : r.rows.Nodup := List.nodup_singleton _
    ∃ e : Tape X 0≃Tape X 0, let E := chart r hr e
      ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧
      ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧ Support r E ∧ TransposeSupport r E ∧
      FirstPrice D E ∧
      (∀ x z,e (x,z)=(x,initialMomentumAt D.frame D.p1 ((2*t,x),z))) ∧
      (∀ x z x' z', ‖((e.symm (x,z)).2-z)-((e.symm (x',z')).2-z')‖≤
        D.a*(‖x-x'‖+(1/2)*‖z-z'‖)) ∧
      (∀ y : S,E y=replaceRow (lift (basis k))
        (fun x z=>initialMomentumAt D.frame D.p1 ((2*t,x),z)) y) ∧
      ∀ a b (z : Input D.p (h+1) d),
        rootReadout D.frame a b (2*t) z=z.1.1+t • (e (z.1.1,comparisonZ a b z)).2 := by
  intro r hr
  have hA : 90≤D.A := by have := D.hA; omega
  have ht2 : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  obtain ⟨f,hf,hRead,hF,hI⟩ := actual_initial_momentum_diffeomorphism_three (depth:=h)
    hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip D.x₀ D.hmode (2*t) ht2
  obtain ⟨g,hg,hPrice⟩ := VisitFreshInitialPricing.actual_root_price hA D.k16 rfl D.cut
    D.hk D.hsc D.hU D.hlip D.x₀ D.hmode (2*t) ht2
  have hfg : f=g := funext fun x=>Equiv.ext fun z=>(hf x z).trans (hg x z).symm
  rw [←hfg] at hPrice
  let e := extend (Equiv.refl X) id f
  obtain ⟨he,hei⟩ := extend_jets (Equiv.refl X) id f contDiff_id contDiff_id contDiff_id hF hI
  obtain ⟨hs,hti⟩ := VisitTraceExtension.parallelChart_jets r.pack r.fill (pack_fill r hr) e he hei
  have hm (x z : X) : f x z=initialMomentumAt D.frame D.p1 ((2*t,x),z) := hf x z
  let R := lift (d:=d) (basis k)
  have hFwd : (fun w : S=>(chart r hr e w).2-w.2)=fun w=>R (f w.1 (R.adjoint w.2)-R.adjoint w.2) := by
    funext w
    rw [show R.adjoint w.2=readBlock k w.2 from adjoint_read k w.2]
    change w.2+R (f w.1 (readBlock k w.2)-readBlock k w.2)-w.2=_
    abel
  have hInv : (fun w : S=>((chart r hr e).symm w).2-w.2)=
      fun w=>R ((f w.1).symm (R.adjoint w.2)-R.adjoint w.2) := by
    funext w
    rw [show R.adjoint w.2=readBlock k w.2 from adjoint_read k w.2]
    change w.2+R ((f w.1).symm (readBlock k w.2)-readBlock k w.2)-w.2=_
    abel
  have hGeom : FirstPrice D (chart r hr e) := by
    intro y
    rw [hFwd,hInv]
    exact ⟨price_lift D k (fun x z=>f x z) (fun x z x' z'=>(hPrice x z x' z').1) y,
      price_lift D k (fun x z=>(f x).symm z) (fun x z x' z'=>(hPrice x z x' z').2) y⟩
  refine ⟨e,he,hei,hs,hti,V0806SignedAmbientJets.support r hr e he hei,
    V0806SignedAmbientJets.transpose_support r hr e hei,hGeom,fun x z=>Prod.ext rfl (hm x z),
    fun x z x' z'=>(hPrice x z x' z').2,?_,?_⟩
  · rintro ⟨x,y⟩
    let w := readBlock k y
    have hw : (lift (basis k)).adjoint y=w := adjoint_read k y
    refine Prod.ext ?_ ?_
    · change x+(x-x)=x
      simp
    · change y+lift (basis k) (f x w-w) =
        y+lift (basis k) (initialMomentumAt D.frame D.p1 ((2*t,x),(lift (basis k)).adjoint y)-
          (lift (basis k)).adjoint y)
      rw [hw,hm]
  · intro a b z
    have h := hRead a b z
    rw [show 2*t/2=t by ring] at h
    exact h

#print axioms actual
end
end ColdStartV13.V0806InitialAmbientJets

#assert_standard_axioms ColdStartV13.V0806InitialAmbientJets.actual
