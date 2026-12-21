import ColdStartV13.VisitTerminalNativeNDisintegrate
namespace ColdStartV13.VisitTerminalPositiveSideUpgrade
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitPositiveNormalizedFibre (mass fibre fibre_markov
  mass_measurable disintegration_identity)
open scoped ProbabilityTheory ENNReal
noncomputable section
set_option maxHeartbeats 600000
variable {Y N O K:Type*}[MeasurableSpace Y][MeasurableSpace N][MeasurableSpace O][MeasurableSpace K]

/-- The actual positive same-Haar retained marginal admits a fixed-N
upgrade of the original conull (Y,N,O) identities. This uses the full
positive physical density, not uniform bounds on, or replacements of,
the original conditional measures. -/
theorem native (mY:Measure Y)(mN:Measure N)(mO:Measure O)(mK:Measure K)
    [SFinite mY][SFinite mN][SFinite mO][SFinite mK]
    (μ:Measure ((Y×N)×K))(g:((Y×N)×K)→ℝ≥0∞)(hg:Measurable g)
    (h0:∀z,mass mK g z≠0)(ht:∀z,mass mK g z≠⊤)
    (hμ:μ=((mY.prod mN).prod mK).withDensity g)
    (P:Measure N)(hP:P≪mN)(R:(Y×N)×O→Prop)
    (hR:∀ᵐ z∂μ.fst.prod mO,R z):
    ∀ᵐ n∂P,∀ᵐ z∂mY.prod mO,R ((z.1,n),z.2):=by
  let old:=mY.prod mN
  let _:IsMarkovKernel (fibre mK g):=fibre_markov mK g hg h0 ht
  have hf:μ.fst=old.withDensity (mass mK g):=by
    rw [hμ]
    change ((old.prod mK).withDensity g).fst=old.withDensity (mass mK g)
    rw [disintegration_identity old mK g hg h0 ht,Measure.fst_compProd]
  have ac:old≪μ.fst:=by
    rw [hf]
    exact withDensity_absolutelyContinuous' (mass_measurable mK g hg).aemeasurable (ae_of_all _ h0)
  have hH:∀ᵐ z∂old.prod mO,R z:=
    hR.filter_mono (ac.prod (show mO≪mO from Measure.AbsolutelyContinuous.rfl)).ae_le
  let S:=Prod.map (@Prod.swap N Y) (id:O→O)
  have mS:Measurable S:=measurable_swap.prodMap measurable_id
  have hS:((mN.prod mY).prod mO).map S=old.prod mO:=by
    rw [←Measure.map_prod_map (mN.prod mY) mO measurable_swap measurable_id,Measure.prod_swap,Measure.map_id]
  have hSwap:∀ᵐ z∂(mN.prod mY).prod mO,R (S z):=ae_of_ae_map mS.aemeasurable (hS.symm ▸ hH)
  let A:((N×Y)×O)≃ᵐ N×(Y×O):=MeasurableEquiv.prodAssoc
  have hA:MeasurePreserving A.symm (mN.prod (mY.prod mO)) ((mN.prod mY).prod mO):=
    (measurePreserving_prodAssoc mN mY mO).symm
  have H:∀ᵐ z∂mN.prod (mY.prod mO),R (S (A.symm z)):=
    ae_of_ae_map hA.measurable.aemeasurable (hA.map_eq.symm ▸ hSwap)
  exact (Measure.ae_ae_of_ae_prod H).filter_mono hP.ae_le
end
end ColdStartV13.VisitTerminalPositiveSideUpgrade
#print axioms ColdStartV13.VisitTerminalPositiveSideUpgrade.native
