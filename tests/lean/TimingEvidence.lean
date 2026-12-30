-- SPDX-License-Identifier: Apache-2.0
import Runtime.Release

/-!
FIFO wall times in nanoseconds from the native job logs of run 52816641935,
revision f0ab44844f5f7f1612d476e3aba8fe1c6c75c7d8. The kernel checks the
verdict on these values. It cannot authenticate logs or predict future times.
-/
namespace PF.TimingEvidence
open PF.Runtime.Release

-- Job 163494458008, test1, release1, release2, test2, test3, release3.
def lane1 : List Sample := [
  ⟨353692, 411058⟩,
  ⟨358008, 455465⟩,
  ⟨383927, 433642⟩,
  ⟨379390, 411138⟩,
  ⟨350997, 429536⟩,
  ⟨357928, 433691⟩]

-- Job 163494458069, release1, test1, test2, release2, release3, test3.
def lane2 : List Sample := [
  ⟨376879, 433144⟩,
  ⟨344860, 431471⟩,
  ⟨346152, 422247⟩,
  ⟨380013, 434225⟩,
  ⟨357850, 433614⟩,
  ⟨347113, 411190⟩]

-- Job 163494458111, test1, release1, release2, test2, test3, release3.
def lane3 : List Sample := [
  ⟨1098591, 1024121⟩,
  ⟨1137661, 1021802⟩,
  ⟨1106220, 1030709⟩,
  ⟨1122289, 1042837⟩,
  ⟨1091667, 1015342⟩,
  ⟨1134922, 1042165⟩]

-- Job 163494458253, release1, test1, test2, release2, release3, test3.
def lane4 : List Sample := [
  ⟨642765, 626961⟩,
  ⟨643135, 630567⟩,
  ⟨643255, 630977⟩,
  ⟨661453, 618298⟩,
  ⟨657467, 635544⟩,
  ⟨654843, 614672⟩]

def observations := lane1 ++ lane2 ++ lane3 ++ lane4

theorem recorded_population : observations.length = 24 ∧
    (observations.filter fast).length = 18 ∧ lane3.length = 6 ∧
    lane3.all (fun s => decide (1000000 ≤ s.push ∧ 1000000 ≤ s.pop)) = true := by
  decide

theorem recorded_block (auth others : Bool) (r : Report) (now : Nat) :
    eligible auth others r now observations = false := by
  exact one_miss_blocks auth others r now observations ⟨1098591, 1024121⟩
    (by decide) (by decide)

theorem boundary : fast ⟨999999,999999⟩ = true ∧
    fast ⟨1000000,1⟩ = false ∧ fast ⟨1,1000000⟩ = false ∧
    fast ⟨0,1⟩ = false := by decide

end PF.TimingEvidence
