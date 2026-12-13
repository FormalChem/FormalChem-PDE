/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.Basic
public import FormalChemPDE.ManyBody.Config
public import FormalChemPDE.ManyBody.SobolevH1
public import FormalChemPDE.ManyBody.Antisymmetric
public import FormalChemPDE.ManyBody.SobolevL6
public import FormalChemPDE.Coulomb.Hardy3D
public import FormalChemPDE.Coulomb.ClosedFormSelfAdjoint
public import FormalChemPDE.Coulomb.ManyBodyHamiltonian
public import FormalChemPDE.DFT.AbstractTwoStateHK
public import FormalChemPDE.DFT.Theorem4E1
public import FormalChemPDE.Periodic.FiberOperatorSquare8A9
public import FormalChemPDE.Periodic.Vendor.TorusGaussianWindow
public import FormalChemPDE.Periodic.Vendor.VectorTorusTransference
public import FormalChemPDE.Periodic.SobolevTorus3
public import FormalChemPDE.Periodic.CalderonZygmundTorus3
public import FormalChemPDE.Periodic.PeriodicManyBody
public import FormalChemPDE.Periodic.PeriodicGibbs
public import FormalChemPDE.Periodic.PeriodicSpectrum
public import FormalChemPDE.Periodic.PeriodicDensityIdentity
public import FormalChemPDE.Periodic.Theorem8A
public import FormalChemPDE.Periodic.Theorem8ABounds
public import FormalChemPDE.Periodic.ThermalSemigroupAnalytic
public import FormalChemPDE.Periodic.ThermalAnalyticity
public import FormalChemPDE.Periodic.Theorem8BThermal
public import FormalChemPDE.Periodic.Theorem8BHelpers
public import FormalChemPDE.Periodic.Theorem8B
public import FormalChemPDE.UCP.EuclideanSobolev
public import FormalChemPDE.UCP.CarlemanWeight
public import FormalChemPDE.UCP.CoordAbsorption
public import FormalChemPDE.UCP.GarrigueUCP
public import FormalChemPDE.UCP.EuclideanH2
public import FormalChemPDE.UCP.DischargeUCP
public import FormalChemPDE.FeynmanKac.TorusHeatKernel
public import FormalChemPDE.FeynmanKac.DiscreteTrotterBridge
public import FormalChemPDE.FeynmanKac.TrotterSemigroupLimit
public import FormalChemPDE.FeynmanKac.SingletPositivity
public import FormalChemPDE.UnconditionalDFT

/-!
# FormalChemPDE

Continuous 3D many-body Coulomb quantum PDE infrastructure library in Lean 4.
Zero `sorry`, zero custom axioms (strictly `[propext, Classical.choice, Quot.sound]`).
-/
