package collect_test

import (
	"fmt"
	"math"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleRangeStep() {
	fmt.Println(collect.RangeStep(0, 10, 3).All())
	fmt.Println(collect.RangeStep(10, 0, 4).All())
	// A float range is an integer range, mapped.
	fmt.Println(collect.Range(0, 4).Map(func(i int) float64 { return float64(i) / 4 }).All())
	// Output:
	// [0 3 6 9]
	// [10 6 2]
	// [0 0.25 0.5 0.75 1]
}

func TestRangeStep(t *testing.T) {
	assertEqual(t, collect.RangeStep(10, 0, -3).All(), []int{10, 7, 4, 1})
	assertEqual(t, collect.RangeStep(10, 0, 3).All(), []int{10, 7, 4, 1})
	assertEqual(t, collect.RangeStep[uint8](0, 255, 100).All(), []uint8{0, 100, 200})
	assertEqual(t, collect.RangeStep[int8](-128, 127, 100).All(), []int8{-128, -28, 72})
	assertPanicsWith(t, collect.ErrInvalidArgument, func() { collect.RangeStep(0, 1, 0) })
}

// A float range is an integer range, mapped. Each number is rounded once, so
// it reaches to, where adding 0.1 three times passes 0.3.
func TestRangeStepFloatByMap(t *testing.T) {
	tenths := func(i int) float64 { return float64(i) / 10 }
	assertEqual(t, collect.Range(0, 3).Map(tenths).All(), []float64{0, 0.1, 0.2, 0.3})
	assertEqual(t, collect.Range(0, 10).Map(tenths).All(), []float64{0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1})
}

// It yields to only if step divides the distance.
func TestRangeStepTo(t *testing.T) {
	assertEqual(t, collect.RangeStep(0, 9, 3).All(), []int{0, 3, 6, 9})
	assertEqual(t, collect.RangeStep(0, 10, 3).All(), []int{0, 3, 6, 9})
	assertEqual(t, collect.RangeStep(0, 11, 3).All(), []int{0, 3, 6, 9})
	assertEqual(t, collect.RangeStep(5, 5, 3).All(), []int{5})
	assertEqual(t, collect.RangeStep(0, math.MaxInt, math.MaxInt).All(), []int{0, math.MaxInt})
	assertEqual(t, collect.RangeStep(0, math.MinInt, math.MinInt).All(), []int{0, math.MinInt})
}

func TestRangeStepStopsEarly(t *testing.T) {
	assertStopsEarly(t, collect.RangeStep(0, 100, 3).Seq())
	assertStopsEarly(t, collect.RangeStep(math.MaxInt-200, math.MaxInt, 3).Seq())
}
