import Riveros.AddCube
import Riveros.Affine
import Riveros.AffineGen
import Riveros.Branch
import Riveros.BranchControl
import Riveros.BranchControl2
import Riveros.BranchControl3
import Riveros.Wf
import Riveros.ClauseShift
import Riveros.StepCnf
import Riveros.StepAssemble
import Riveros.StepBranch
import Riveros.StepGrid
import Riveros.BranchMux
import Riveros.BranchTape
import Riveros.Builder
import Riveros.Circuit
import Riveros.ClauseMask
import Riveros.Clonic
import Riveros.CompileMachine
import Riveros.Complexity
import Riveros.ComplexityClosure
import Riveros.ComplexityInter
import Riveros.Config
import Riveros.Contain
import Riveros.CubeDiff
import Riveros.CubeInter
import Riveros.Cubes
import Riveros.CubeVolume
import Riveros.Dfcnf
import Riveros.Dispatch
import Riveros.Dsop
import Riveros.Encoding
import Riveros.FisicaAnalitica
import Riveros.FisicaCierre
import Riveros.FisicaFases
import Riveros.FisicaSelector
import Riveros.FourierSparsity
import Riveros.Hess
import Riveros.IndiceFredholm
import Riveros.Machine
import Riveros.MaskAlgebra
import Riveros.Mux
import Riveros.Parity
import Riveros.Query
import Riveros.SATEquation
import Riveros.SatVerifier
import Riveros.Tableau
import Riveros.Trans
import Riveros.Walsh
import Riveros.Witness

/-!
# Riveros — formalización en Lean 4 de las Obras de Oscar Riveros

Raíz de la biblioteca: importa los 51 módulos del proyecto. Con

```lean
import Riveros
```

se tiene todo el desarrollo.

Recorrido por dependencias:

* **La ecuación SAT generalizada**: `Riveros.SATEquation`, `Riveros.ClauseMask`,
  `Riveros.Parity`, `Riveros.MaskAlgebra`, `Riveros.CubeVolume`, `Riveros.Cubes`.
* **Subcubos y DSOP**: `Riveros.CubeDiff`, `Riveros.AddCube`, `Riveros.Witness`,
  `Riveros.Dsop`, `Riveros.CubeInter`, `Riveros.Contain`, `Riveros.Query`,
  `Riveros.Dfcnf`.
* **Fourier**: `Riveros.Walsh`, `Riveros.Hess`, `Riveros.FourierSparsity`,
  `Riveros.Affine`, `Riveros.AffineGen`.
* **Complejidad**: `Riveros.Complexity`, `Riveros.Encoding`, `Riveros.SatVerifier`,
  `Riveros.ComplexityClosure`, `Riveros.ComplexityInter` (cierre de `P` por `∩`, `∪` y
  complemento bajo la disciplina `noSwap`).
* **Cook–Levin (en curso)**: `Riveros.Machine`, `Riveros.CompileMachine`,
  `Riveros.Config`, `Riveros.Tableau`, `Riveros.Circuit`, `Riveros.Builder`,
  `Riveros.Trans`, `Riveros.Mux`, `Riveros.Dispatch`, `Riveros.Branch` (etapa 4b-4,
  trancha 1: las 12 ramas de registro `branch_outTrue` … `branch_resetW`),
  `Riveros.BranchMux` (trancha 2: el bloque de lectura `readGates_val` y las 7 ramas con
  lectura a posición variable `branch_readBitToOut` … `branch_auxHeadToOut`),
  `Riveros.BranchTape` (trancha 3: el marco de cinco zonas `asgZones`/`branch_zones`, los
  desplazamientos `dataPush`/`dataPop` y las 9 ramas que escriben en las cintas
  `branch_push` … `branch_witPrependOut`, más `wf_push_desborda`).
* **Fisica Riveriana**: `Riveros.FisicaSelector` (salto interfacial, simplex,
  métrica simplecial inducida, conteo de potencias), `Riveros.FisicaFases`
  (potencial de Landau, bifurcación térmica, ley crítica de masa, disipación),
  `Riveros.FisicaCierre` (banco finito, módulo de certificación, residuo de
  cierre, volumen gris, superficie de falsación, índice 1D) y la **capa analítica
  en `ℝ`** (Mathlib): `Riveros.FisicaAnalitica` (BPS, modos cero, solitón, softmax)
  y `Riveros.IndiceFredholm` (Lema C.1 y Teorema C.2: `kerQ_unico`, `indice_formula_C2`,
  `cuadradoIntegrable_psiSoliton`, `teorema_C2_soliton`).

El paquete depende de Mathlib `v4.37.1` (`lakefile.toml`). Estado y fuentes en
`../docs/PLAN_PRUEBAS_LEAN.md`.
-/
