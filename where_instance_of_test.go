package collect_test

import (
	"fmt"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleCollection_WhereInstanceOf() {
	values := collect.Of[any](1, "a", 2, whereInstanceOfSquare(3))

	fmt.Println(values.WhereInstanceOf[int]().All())
	fmt.Println(values.WhereInstanceOf[whereInstanceOfShape]().Map(whereInstanceOfShape.area).All())
	// Output:
	// [1 2]
	// [9]
}

type whereInstanceOfShape interface{ area() int }

type whereInstanceOfSquare int

func (s whereInstanceOfSquare) area() int { return int(s * s) }

func TestWhereInstanceOf(t *testing.T) {
	values := collect.Of[any](1, "a", 2, whereInstanceOfSquare(3))
	assertEqual(t, values.WhereInstanceOf[int]().All(), []int{1, 2})
	shapes := values.WhereInstanceOf[whereInstanceOfShape]().Map(whereInstanceOfShape.area).All()
	assertEqual(t, shapes, []int{9})
	assertEqual(t, collect.Of(fmt.Errorf("x")).WhereInstanceOf[fmt.Stringer]().All(), nil)
}

func TestWhereInstanceOfStopsEarly(t *testing.T) {
	assertStopsEarly(t, endlessSource().WhereInstanceOf[int]().Seq())
}

func ExampleKeyedCollection_WhereInstanceOf() {
	c := collect.Of[any](1, "a", 2).Keyed().WhereInstanceOf[int]()

	fmt.Println(c.Keys().All(), c.Values().All())
	// Output: [0 2] [1 2]
}

func TestKeyedWhereInstanceOfStopsEarly(t *testing.T) {
	assertStopsEarly2(t, endlessSource().Keyed().WhereInstanceOf[int]().Seq())
}
