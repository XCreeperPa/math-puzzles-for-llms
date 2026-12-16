import Cert
open Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def ops3 : List Op := [
  .g 2 0 2000000,
  .g 1 1000000 2000000,
  .g 0 1000000 1000000,
  .g 2 0 0,
  .g 2 1000000 0,
  .g 2 1000000 (-1000000),
  .g 0 500000 381967,
  .g 1 500000 1618033,
  .s 7,
  .g 1 0 500000,
  .g 0 1000000 500000,
  .g 0 1000000 (-2000000),
  .g 1 1000000 500000,
  .g 1 1000000 (-2000000)]

theorem checked3 : check 3 27 ops3 = true := by decide +kernel
#print axioms checked3

def ops4 : List Op := [
  .g 3 0 3000000,
  .g 2 2000000 3000000,
  .g 1 1000000 2000000,
  .g 0 1000000 1000000,
  .g 3 0 0,
  .g 3 2000000 0,
  .g 3 2000000 (-1000000),
  .g 0 500000 677125,
  .g 1 500000 1704587,
  .g 2 1000000 2732050,
  .s 86,
  .g 2 0 1000000,
  .g 1 1000000 500000,
  .g 0 2000000 500000,
  .g 0 2000000 (-3000000),
  .g 1 2000000 500000,
  .g 1 2000000 (-3000000),
  .g 2 2000000 1000000,
  .g 2 2000000 (-2000000)]

theorem checked4 : check 4 276 ops4 = true := by decide +kernel
#print axioms checked4

def ops5 : List Op := [
  .g 4 0 4000000,
  .g 3 3000000 4000000,
  .g 2 2000000 3000000,
  .g 1 1000000 2000000,
  .g 0 1000000 1000000,
  .g 4 0 0,
  .g 4 3000000 0,
  .g 4 3000000 (-1000000),
  .g 0 1000000 0,
  .g 1 1000000 1000000,
  .g 2 2000000 2000000,
  .g 3 1000000 4000000,
  .r 3,
  .g 2 2000000 4000000,
  .g 1 1000000 3000000,
  .g 0 1000000 2000000,
  .g 3 0 0,
  .g 3 3000000 0,
  .g 3 3000000 (-2000000),
  .g 0 500000 1000000,
  .g 1 500000 2250000,
  .g 2 1000000 3500000,
  .s 13,
  .g 2 0 1000000,
  .g 1 1000000 500000,
  .g 0 3000000 (-4000000),
  .g 1 3000000 500000,
  .g 1 3000000 (-4000000),
  .g 2 3000000 1000000,
  .g 2 3000000 (-3000000)]

theorem checked5 : check 5 68 ops5 = true := by decide +kernel
#print axioms checked5

-- Same final pose and adjusted cost, but just one round instead of seven.
example : check 3 15 (ops3.set 8 (.s 1)) = false := by decide +kernel
example : check 3 27 (ops3.set 0 (.g 2 (-1) 2000000)) = false := by decide +kernel
